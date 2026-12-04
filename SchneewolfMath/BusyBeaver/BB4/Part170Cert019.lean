import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1602M : Machine 4 := unpackMachine4 716853357
noncomputable def c1602tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cc3c03330cccc03f300f0c33c30000c03030cc0c00330
noncomputable def c1602tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcc003c730cccf33333cccf033330cccfc33ff0cc0333f0c
noncomputable def c1602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1602tll c1602tlr
noncomputable def c1602trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcd0c0380ccd33334c3cd33c3400cd30034cc0d30c34c0cd
noncomputable def c1602trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fccc0f3333ccc3f3330ccc3330cc383f0e300cccf33
noncomputable def c1602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1602trl c1602trr
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1602t⟩
theorem c1602tll_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tll.values = true := by
  decide +kernel
theorem c1602tlr_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tlr.values = true := by
  decide +kernel
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1602tll c1602tlr (by decide +kernel) c1602tll_closed c1602tlr_closed
theorem c1602trl_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602trl.values = true := by
  decide +kernel
theorem c1602trr_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602trr.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1602trl c1602trr (by decide +kernel) c1602trl_closed c1602trr_closed
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 2) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 716853377
noncomputable def c1603tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa601e1152ea9800040c000a01e2aa2ea98003444d69a000060000062ae18000000000600aa38000180569a00006015a6800040c
noncomputable def c1603tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15750e38ae8bab401e2ba00550e38ae82dd438e2ba2f750078ae8015401e2ba0b750078ae855d401e2ba0aad0078ae8
noncomputable def c1603tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1487803529440) c1603tlll c1603tllr
noncomputable def c1603tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7b8f15ba9016e3c56ea4aab8f15ba9baae3c56ea40550003c1d0000000ca0400055c328100003c55c540028f15ba9
noncomputable def c1603tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaad0003c352def1c56ea557bc715ba9bdef1c56ea4aabc715ba9bdee3c56ea4002c715ba9016f1c56ea6eabc715ba9
noncomputable def c1603tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476276607913) c1603tlrl c1603tlrr
noncomputable def c1603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261237267176) c1603tll c1603tlr
noncomputable def c1603trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e2ae50e55d43c56fa6f750f15be9000a00014380550f15be956b4000f0d4aad0071c35bab401c70d4b750f15be9
noncomputable def c1603trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b807855655d401a353af750068d4e01543c2353af750008d4ebab400234d8b750008d4e55d40023538b750068d4e
noncomputable def c1603trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733634137398) c1603trll c1603trlr
noncomputable def c1603trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500003832dee38e155957b8e38556bdee38e155af7b8078556baae01e1558b7b807855655ee01e155805b8e38556
noncomputable def c1603trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7500719e355d4000e78ef7500039e32dd401c678c0550f159bb56b40001a8eead00036a32ab401e1a8cb7500039e3
noncomputable def c1603trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207535265443) c1603trrl c1603trrr
noncomputable def c1603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733231940950) c1603trl c1603trr
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207535279157) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x38e003c0f1500e38ab80018000), (unpackWindows 15 3 5 0xad6aead155abdeeabdcb7bdd572aae02def752aea2dd402a80028000), c1603t⟩
theorem c1603tlll_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlll.values = true := by
  decide +kernel
theorem c1603tllr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tllr.values = true := by
  decide +kernel
theorem c1603tll_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1487803529440) c1603tlll c1603tllr (by decide +kernel) c1603tlll_closed c1603tllr_closed
theorem c1603tlrl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlrl.values = true := by
  decide +kernel
theorem c1603tlrr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlrr.values = true := by
  decide +kernel
theorem c1603tlr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476276607913) c1603tlrl c1603tlrr (by decide +kernel) c1603tlrl_closed c1603tlrr_closed
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261237267176) c1603tll c1603tlr (by decide +kernel) c1603tll_closed c1603tlr_closed
theorem c1603trll_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trll.values = true := by
  decide +kernel
theorem c1603trlr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trlr.values = true := by
  decide +kernel
theorem c1603trl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733634137398) c1603trll c1603trlr (by decide +kernel) c1603trll_closed c1603trlr_closed
theorem c1603trrl_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trrl.values = true := by
  decide +kernel
theorem c1603trrr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trrr.values = true := by
  decide +kernel
theorem c1603trr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207535265443) c1603trrl c1603trrr (by decide +kernel) c1603trrl_closed c1603trrr_closed
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733231940950) c1603trl c1603trr (by decide +kernel) c1603trl_closed c1603trr_closed
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 2) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207535279157) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 716853437
noncomputable def c1604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f3033c3cf00cc333000c0c30f0c0f30
noncomputable def c1604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcfcf0cfcf3f333c30f3c3c0cf0f3c
noncomputable def c1604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1604tll c1604tlr
noncomputable def c1604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c40cd03c70f133c70cd
noncomputable def c1604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3ccf0eff34c0ef03bf0e
noncomputable def c1604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1604trl c1604trr
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1604t⟩
theorem c1604tll_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tll.values = true := by
  decide +kernel
theorem c1604tlr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tlr.values = true := by
  decide +kernel
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1604tll c1604tlr (by decide +kernel) c1604tll_closed c1604tlr_closed
theorem c1604trl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trl.values = true := by
  decide +kernel
theorem c1604trr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trr.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1604trl c1604trr (by decide +kernel) c1604trl_closed c1604trr_closed
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 717013457
noncomputable def c1605tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf3c33cfccc3303c00cf03330cccc33030000c3c03000cc0f330
noncomputable def c1605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf10f3c730f13c3c7f0f13c0c400f1cccf0f33cfccf030f1
noncomputable def c1605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1605tll c1605tlr
noncomputable def c1605trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff337f0020f3373ccd3f3340ccd33334c0cd3f3c7fcf1f0337cccd
noncomputable def c1605trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3f33cfc033303cfc0f33cc3bf30e3c03bf00e0cc38c033
noncomputable def c1605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1605trl c1605trr
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1605t⟩
theorem c1605tll_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tll.values = true := by
  decide +kernel
theorem c1605tlr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tlr.values = true := by
  decide +kernel
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1605tll c1605tlr (by decide +kernel) c1605tll_closed c1605tlr_closed
theorem c1605trl_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605trl.values = true := by
  decide +kernel
theorem c1605trr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605trr.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1605trl c1605trr (by decide +kernel) c1605trl_closed c1605trr_closed
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 717173457
noncomputable def c1606tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf0333ccc0f0033c30cf333303ccc00330000c330300ccc3f330
noncomputable def c1606tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c43cf1cc3c4f0f1fc3c4f031003c4c0313ccf3f33cf00c430f1
noncomputable def c1606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1606tll c1606tlr
noncomputable def c1606trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff33730020f3373ccd3f3340ccd33334c0cd3f3c7fcf1f0337cccd
noncomputable def c1606trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccf3f00ccc0f3f03ccf30efcc3bf00e0c038f00e0cc38c033
noncomputable def c1606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1606trl c1606trr
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1606t⟩
theorem c1606tll_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tll.values = true := by
  decide +kernel
theorem c1606tlr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tlr.values = true := by
  decide +kernel
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1606tll c1606tlr (by decide +kernel) c1606tll_closed c1606tlr_closed
theorem c1606trl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606trl.values = true := by
  decide +kernel
theorem c1606trr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606trr.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1606trl c1606trr (by decide +kernel) c1606trl_closed c1606trr_closed
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 717333457
noncomputable def c1607tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33cc0cf0c33ccc0f0f330fccc0033c0ccc0c330f0cc00330000c33030c0cc33330
noncomputable def c1607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c4f0f1fc3c70cf10c3c400f1c03c7f33ccccf0f33c3c0c730f1
noncomputable def c1607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1607tll c1607tlr
noncomputable def c1607trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30002ff3340002cf337cccd0f334fccdc3337c0cd03337fcf1cf3c4fcf130334cccd
noncomputable def c1607trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3303ccc033f00cfc0f33cc38330eccc38f00efc008300efc03bf30e
noncomputable def c1607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1607trl c1607trr
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1607t⟩
theorem c1607tll_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tll.values = true := by
  decide +kernel
theorem c1607tlr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tlr.values = true := by
  decide +kernel
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1607tll c1607tlr (by decide +kernel) c1607tll_closed c1607tlr_closed
theorem c1607trl_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607trl.values = true := by
  decide +kernel
theorem c1607trr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607trr.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1607trl c1607trr (by decide +kernel) c1607trl_closed c1607trr_closed
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 717493457
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf0333ccc0f0033c30cf333303ccc00330000c330300ccc3f330
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c4f0f1fc3c40cf1003c430f13ccf3f33c3c0c730f1
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fccdfc0083ccdcf334fccd03334cccdff3c4c0cdf0337cccd
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3f33cfc033303cfc0f33cc3bf30e3c03bf00e0cc38c033
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 2) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 717813457
noncomputable def c1609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c33ccc0f0f03cfc0f333303ccc00330000c330300ccc3f330
noncomputable def c1609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c40cf10c3c730f13c3c4f031fc0c4f33c0ccf3333cfccf000f1
noncomputable def c1609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c1609tll c1609tlr
noncomputable def c1609trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f337fccdf33343ccdcf337c0cd03337fcf1cf3c4fcf130334cccd
noncomputable def c1609trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccf3f00ccc0f3f03ccf30efcc3bf00e0c038f00e0cc38c033
noncomputable def c1609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1609trl c1609trr
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1609t⟩
theorem c1609tll_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tll.values = true := by
  decide +kernel
theorem c1609tlr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tlr.values = true := by
  decide +kernel
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c1609tll c1609tlr (by decide +kernel) c1609tll_closed c1609tlr_closed
theorem c1609trl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trl.values = true := by
  decide +kernel
theorem c1609trr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609trr.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1609trl c1609trr (by decide +kernel) c1609trl_closed c1609trr_closed
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 717973457
noncomputable def c1610tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30cf0f03c0c0f3303cfc0f333303ccc00330000c330300ccc3f330
noncomputable def c1610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf10f3c4f0f10c3c730f1fc3c4f031fc0c4f33c0ccf3333cfccf000f1
noncomputable def c1610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c1610tll c1610tlr
noncomputable def c1610trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccdff3343ccd33337cccdcf334c0cdf0334f00d3f3c7fcf1fc0340ccd
noncomputable def c1610trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccf3f00ccc0f3f03ccf30efcc3bf00e0c038f00e0cc38c033
noncomputable def c1610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1610trl c1610trr
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1610t⟩
theorem c1610tll_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tll.values = true := by
  decide +kernel
theorem c1610tlr_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tlr.values = true := by
  decide +kernel
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c1610tll c1610tlr (by decide +kernel) c1610tll_closed c1610tlr_closed
theorem c1610trl_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610trl.values = true := by
  decide +kernel
theorem c1610trr_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610trr.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1610trl c1610trr (by decide +kernel) c1610trl_closed c1610trr_closed
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 2) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 718133457
noncomputable def c1611tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf0333ccc0f0033c30cf333303ccc00330000c330300ccc3f330
noncomputable def c1611tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c4f0f1fc3c40cf1003c430f13ccf3f33c3c0c730f1
noncomputable def c1611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1611tll c1611tlr
noncomputable def c1611trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fccdfc0083ccdcf334fccd03334cccdff3c4c0cdf0337cccd
noncomputable def c1611trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3f33cfc033303cfc0f33cc3bf30e3c03bf00e0cc38c033
noncomputable def c1611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1611trl c1611trr
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1611t⟩
theorem c1611tll_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tll.values = true := by
  decide +kernel
theorem c1611tlr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tlr.values = true := by
  decide +kernel
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1611tll c1611tlr (by decide +kernel) c1611tll_closed c1611tlr_closed
theorem c1611trl_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611trl.values = true := by
  decide +kernel
theorem c1611trr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611trr.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1611trl c1611trr (by decide +kernel) c1611trl_closed c1611trr_closed
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 718613457
noncomputable def c1612tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf3c33cfccc3303c00cf03330cccc3f030000c3303000cc0f330
noncomputable def c1612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c73cf13c3c7f0f1033c400f10c3c7f33ccccf0f33c3c0c730f1
noncomputable def c1612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1612tll c1612tlr
noncomputable def c1612trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f337fccdf33343ccdcf337f0cd03337c0cdff3c4c0cd3c334cccd
noncomputable def c1612trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccf3f00ccc0f3f03ccf30efcc3bf00e0c038f00e0cc38c033
noncomputable def c1612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1612trl c1612trr
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1612t⟩
theorem c1612tll_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tll.values = true := by
  decide +kernel
theorem c1612tlr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tlr.values = true := by
  decide +kernel
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1612tll c1612tlr (by decide +kernel) c1612tll_closed c1612tlr_closed
theorem c1612trl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trl.values = true := by
  decide +kernel
theorem c1612trr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612trr.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1612trl c1612trr (by decide +kernel) c1612trl_closed c1612trr_closed
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 718773457
noncomputable def c1613tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf0333ccc0f0033c30cf333303ccc00330000c330300ccc3f330
noncomputable def c1613tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf10f3c730f13c3c7f0f1fc0c400f13ccf3f33c3c0c430f1
noncomputable def c1613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1613tll c1613tlr
noncomputable def c1613trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff337f0320f3373ccd3f3340ccd33334c0cd3f3c7fcf1f0337cccd
noncomputable def c1613trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3f33cfc033303cfc0f33cc3bf30e3c03bf00e0cc38c033
noncomputable def c1613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1613trl c1613trr
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1613t⟩
theorem c1613tll_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tll.values = true := by
  decide +kernel
theorem c1613tlr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tlr.values = true := by
  decide +kernel
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1613tll c1613tlr (by decide +kernel) c1613tll_closed c1613tlr_closed
theorem c1613trl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613trl.values = true := by
  decide +kernel
theorem c1613trr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613trr.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1613trl c1613trr (by decide +kernel) c1613trl_closed c1613trr_closed
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 718933457
noncomputable def c1614tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf0333ccc0f0033c30cf333303ccc00330000c330300ccc3f330
noncomputable def c1614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c4f0f1fc3c40cf1003c430f13ccf3f33c3c0c730f1
noncomputable def c1614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1614tll c1614tlr
noncomputable def c1614trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fccdfc0c83ccdcf334fccd03334cccdff3c4c0cdf0337cccd
noncomputable def c1614trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3f33cfc033303cfc0f33cc3bf30e3c03bf00e0cc38c033
noncomputable def c1614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1614trl c1614trr
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1614t⟩
theorem c1614tll_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tll.values = true := by
  decide +kernel
theorem c1614tlr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tlr.values = true := by
  decide +kernel
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1614tll c1614tlr (by decide +kernel) c1614tll_closed c1614tlr_closed
theorem c1614trl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trl.values = true := by
  decide +kernel
theorem c1614trr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trr.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1614trl c1614trr (by decide +kernel) c1614trl_closed c1614trr_closed
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 719093457
noncomputable def c1615tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c33c0ccf0033cfccc3303c30cf03330cccc3f030000c3303000cc0f330
noncomputable def c1615tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c4fcf1fc3c40cf10f3c430f1cc3c4f0313ccf3f33c003c4f0f1
noncomputable def c1615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1615tll c1615tlr
noncomputable def c1615trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff337f0320f3373ccd3f3340ccd33334f0cd30337c0cdfc337cccd
noncomputable def c1615trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccf3fc0ccc0f3f03cff30e300cc330e3c03bf00e3cc3bc033
noncomputable def c1615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1615trl c1615trr
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1615t⟩
theorem c1615tll_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tll.values = true := by
  decide +kernel
theorem c1615tlr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tlr.values = true := by
  decide +kernel
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1615tll c1615tlr (by decide +kernel) c1615tll_closed c1615tlr_closed
theorem c1615trl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trl.values = true := by
  decide +kernel
theorem c1615trr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615trr.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1615trl c1615trr (by decide +kernel) c1615trl_closed c1615trr_closed
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 719413457
noncomputable def c1616tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33cf0cf3f03ccc0f0f03c00cf333303ccc00330000c330300ccc3f330
noncomputable def c1616tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f1033c730f1003c430f13c3c7f0fc3c0c7f33ccccf0f33c3c3f3f031
noncomputable def c1616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1616tll c1616tlr
noncomputable def c1616trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccdff3343ccd33337cccdcf334c0cdf0337fcf1cf3c4fcf1fc0340ccd
noncomputable def c1616trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccf3f00ccc0f3f03ccf30efcc3bf00e0c038f00e0cc38c033
noncomputable def c1616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1616trl c1616trr
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1616t⟩
theorem c1616tll_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tll.values = true := by
  decide +kernel
theorem c1616tlr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tlr.values = true := by
  decide +kernel
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1616tll c1616tlr (by decide +kernel) c1616tll_closed c1616tlr_closed
theorem c1616trl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616trl.values = true := by
  decide +kernel
theorem c1616trr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616trr.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1616trl c1616trr (by decide +kernel) c1616trl_closed c1616trr_closed
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 719573457
noncomputable def c1617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf0333ccc0f0033c30cf333303ccc00330000c330300ccc3f330
noncomputable def c1617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c4fcf1fc3c40cf10f3c430f1cc3c4f0313ccf3f33c003c4f0f1
noncomputable def c1617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1617tll c1617tlr
noncomputable def c1617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff337f0320f3373ccd3f3340ccd33334f0cd30337c0cdfc337cccd
noncomputable def c1617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3f33cfc033303cfc0f33cc3bf30e3c03bf00e0cc38c033
noncomputable def c1617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1617trl c1617trr
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1617t⟩
theorem c1617tll_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tll.values = true := by
  decide +kernel
theorem c1617tlr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tlr.values = true := by
  decide +kernel
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1617tll c1617tlr (by decide +kernel) c1617tll_closed c1617tlr_closed
theorem c1617trl_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617trl.values = true := by
  decide +kernel
theorem c1617trr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617trr.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1617trl c1617trr (by decide +kernel) c1617trl_closed c1617trr_closed
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 2) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 717013477
noncomputable def c1618tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303c00cf0c03c3ccc3f330f00f003300ccc3c030000c0c030cc0c33330
noncomputable def c1618tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0cdcc3c4f0f1fc3c7f33c003c7333cf0cf0333c3ccf030f1
noncomputable def c1618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c1618tll c1618tlr
noncomputable def c1618trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc308f0c2cc008f0020c30b3ccd3f337cccd03334cccd0f337fccd
noncomputable def c1618trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ccccf30cc38c033f00cc300e3c038fcc20f30b3cc2ff30bf00e
noncomputable def c1618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c1618trl c1618trr
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1618t⟩
theorem c1618tll_closed : every (GhostNGram.checkLocal c1618M c1618S 2) c1618tll.values = true := by
  decide +kernel
theorem c1618tlr_closed : every (GhostNGram.checkLocal c1618M c1618S 2) c1618tlr.values = true := by
  decide +kernel
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 2) c1618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c1618tll c1618tlr (by decide +kernel) c1618tll_closed c1618tlr_closed
theorem c1618trl_closed : every (GhostNGram.checkLocal c1618M c1618S 2) c1618trl.values = true := by
  decide +kernel
theorem c1618trr_closed : every (GhostNGram.checkLocal c1618M c1618S 2) c1618trr.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 2) c1618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c1618trl c1618trr (by decide +kernel) c1618trl_closed c1618trr_closed
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 2) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 717173477
noncomputable def c1619tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6552a52af21954800abc86552052af20acd814abc80001ccc0600002aaeecb000000000600ac380001800000ecc0600002807ccb0
noncomputable def c1619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560003e1daa6400014340005dd981500003e6605400000032810158abbb750acaaaee4e42b2a01f13900006603281
noncomputable def c1619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 742401551304) c1619tll c1619tlr
noncomputable def c1619trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800060eaa64a5295759b9294a55d0158a55ddb6a99014a55d2b2aa55dc96a99000a55d66e400295759b9014a55d
noncomputable def c1619trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560f99ac36552000e5c8056000038301597766b0d954a95793a000bccc1839954815793a2b36055e4e8acda95793a
noncomputable def c1619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733152782) c1619trl c1619trr
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741554353957) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x7c1f3377654ab8157e660ecc1577294a029400280018000), (unpackWindows 6 3 5 0xacd95950158caa40028000), c1619t⟩
theorem c1619tll_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619tll.values = true := by
  decide +kernel
theorem c1619tlr_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619tlr.values = true := by
  decide +kernel
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 742401551304) c1619tll c1619tlr (by decide +kernel) c1619tll_closed c1619tlr_closed
theorem c1619trl_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619trl.values = true := by
  decide +kernel
theorem c1619trr_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619trr.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733152782) c1619trl c1619trr (by decide +kernel) c1619trl_closed c1619trr_closed
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741554353957) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 717333477
noncomputable def c1620tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c03030cc0c30330
noncomputable def c1620tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0c33cf0cf0033cfccc0303ccc0f3033c
noncomputable def c1620tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c1620tlll c1620tllr
noncomputable def c1620tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c70cf1333c700f13ccf3f33c003c40cf1
noncomputable def c1620tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3334c0cdf033400cdcf3c4fcf1ff3c700cd
noncomputable def c1620tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1620tlrl c1620tlrr
noncomputable def c1620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1620tll c1620tlr
noncomputable def c1620trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000bfccd0000b3ccd33337cccd0f334fccd
noncomputable def c1620trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3083cc2cf308f0c23c00830c2cc30bf0c2
noncomputable def c1620trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1620trll c1620trlr
noncomputable def c1620trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc38330eccc38c30e3003bc00e0c03bc30e
noncomputable def c1620trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cf0cf3333ccc0f3c00ccc033c03cfc0f3
noncomputable def c1620trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1620trrl c1620trrr
noncomputable def c1620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261314) c1620trl c1620trr
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1620t⟩
theorem c1620tlll_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tlll.values = true := by
  decide +kernel
theorem c1620tllr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tllr.values = true := by
  decide +kernel
theorem c1620tll_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c1620tlll c1620tllr (by decide +kernel) c1620tlll_closed c1620tllr_closed
theorem c1620tlrl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tlrl.values = true := by
  decide +kernel
theorem c1620tlrr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tlrr.values = true := by
  decide +kernel
theorem c1620tlr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1620tlrl c1620tlrr (by decide +kernel) c1620tlrl_closed c1620tlrr_closed
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1620tll c1620tlr (by decide +kernel) c1620tll_closed c1620tlr_closed
theorem c1620trll_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trll.values = true := by
  decide +kernel
theorem c1620trlr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trlr.values = true := by
  decide +kernel
theorem c1620trl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1620trll c1620trlr (by decide +kernel) c1620trll_closed c1620trlr_closed
theorem c1620trrl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trrl.values = true := by
  decide +kernel
theorem c1620trrr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trrr.values = true := by
  decide +kernel
theorem c1620trr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1620trrl c1620trrr (by decide +kernel) c1620trrl_closed c1620trrr_closed
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261314) c1620trl c1620trr (by decide +kernel) c1620trl_closed c1620trr_closed
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 717813477
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c7303c0ccf3333c0ccc33330000c3303000cc0303c
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cc330e300ccc0f33c308fcc203334cccd3c008300e
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 2) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 2) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 2) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 717973477
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550003c1d00010655c540000f157150000000ca04aa9c20c4d42aa601e135000055c328101543832f30002c20caa8000a01e2aa000032ae18000000000600aa3800018000018ab8600055420cbcc
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550f159bb01540000e0c05541959bb2aaf08420c8aab8e1083254d308420c953480038622aae01c20c8002b2ae50e000b8ab9438055421065d2aa708418940550e1065d000a00014395348e10832
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732695037477) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e078ac1958420384003862ae655d08300018000), (unpackWindows 4 3 5 0x2aa602a80028000), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732695037477) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 718133477
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd03337333c003c40cf10ccc33330000c3303000cc3303c
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cf330e300ccc0f30c03b300e3c008f0c23f308330e
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 2) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 2) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 2) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 718613477
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd003c40cf13ccf0333ccccf3f33ccc0f03330cccc3f030000c3303000cc3f03c
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303ccccf30cc3bfcf20c038c033fc3cbf0323c3c8cccdfc3340ccd3c0c8fcf2
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 718773477
noncomputable def c1625tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc3ccf0f0fc3cfc0f3303c3c0f03c3cfccc333303ccc00330000c330300ccc0303c
noncomputable def c1625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30dfc034f30dff3c7f0f1033c4f00dfc0c4f33cfccf0333c30cf3c33ccccf000f1
noncomputable def c1625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c1625tll c1625tlr
noncomputable def c1625trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f20c3cb30f23ccc8f032fc0cbf3323f3343ccdcf334cccdf03340ccdf3337fccd
noncomputable def c1625trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3303ccc033f00cfc0f30cc38300efc038fcf20f3cb3cf2ff3cbf30e
noncomputable def c1625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1625trl c1625trr
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1625t⟩
theorem c1625tll_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tll.values = true := by
  decide +kernel
theorem c1625tlr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tlr.values = true := by
  decide +kernel
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c1625tll c1625tlr (by decide +kernel) c1625tll_closed c1625tlr_closed
theorem c1625trl_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625trl.values = true := by
  decide +kernel
theorem c1625trr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625trr.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1625trl c1625trr (by decide +kernel) c1625trl_closed c1625trr_closed
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 718933477
noncomputable def c1626tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf0333ccc0f0033c30cf333303ccc00330000c330300ccc3f330
noncomputable def c1626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccdcf3340ccd33337cccd033c4c0cd3ccf3f33c003c7c0cd
noncomputable def c1626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1626tll c1626tlr
noncomputable def c1626trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf2ff3cbf0f20f3cb3cf20c3cb30f2ff334f032fc0c8f0f2
noncomputable def c1626trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3f33cfc033303cfc0f33cc3bf30e3c03bf00e0cc38c033
noncomputable def c1626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1626trl c1626trr
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1626t⟩
theorem c1626tll_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tll.values = true := by
  decide +kernel
theorem c1626tlr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tlr.values = true := by
  decide +kernel
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1626tll c1626tlr (by decide +kernel) c1626tll_closed c1626tlr_closed
theorem c1626trl_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626trl.values = true := by
  decide +kernel
theorem c1626trr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626trr.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1626trl c1626trr (by decide +kernel) c1626trl_closed c1626trr_closed
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 719573477
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550003c1d00011655c540000f157150000000ca04aa9c62c4d42aa601e135000055c3281015438b2f30002c62caa8000a01e2aa000032ae18000000000600aa3800018000018ab8600055462cbcc
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550f159bb01540000e0c05545959bb2aaf18c62c8aab8e318b254d318c62c953480038e22aae01c62c8002b2ae50e000b8ab9438055463165d2aa718c58940550e3165d000a00014395348e318b2
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732695041573) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e078ac5958c6238c4038e2ae655d18b00018000), (unpackWindows 4 3 5 0x2aa602a80028000), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732695041573) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 716853497
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd003c40cf13ccf0333ccccf3f33ccc0f03330cccc3f030000c3303000cc3f03c
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf3fc3ccc0f33c3ccccf33c0cc330e300cccccdfc3340ccd0c03bf033
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 716853537
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3fc333f33cfc303f3333ccfcf330fc0ffc00f300cfc00330000c330300ccc3303c
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff3333ccc3f3300cc330e0fc38c0f303f34c0cd0333400f133ff33ffc033c4300e
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 716853557
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4cfc3ff0f3c0cf333cfcf0ff0fcc0cf0ccc003030c03303cc0c3c
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cff0ef038f0ec0cf3cdf3343cdc334cf1f3c40cd3334c0e
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
