import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c461M : Machine 4 := unpackMachine4 12417508457
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0cd0f373cdc03730d03c70f1cfc40cd
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccc33f0ccf33fc080330c0b3023c0b033
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0fffcc00fc03fc0f
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 12545508457
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c000f0cc3c33330000c33030cf0c33f30
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c430cccffc0300c0f0303ccc
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334cf0d30334cc0d003c403f130034c30d
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c00330003c330233f3430020f0083f02
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 12609508457
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330303ccfcd0cc083f0230334cccd30cc4cf31003c4c3cd
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 12673508457
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330303c0cc20fc0800c2000ccc3cd33f34c0cd33cc400f1333343302
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 12737508457
noncomputable def c465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0cd0f373cdc03730d03c70f1cfc40cd
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c465tll c465tlr
noncomputable def c465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3333ccc0f3c0ccc33cc08f0200cc333
noncomputable def c465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00f0fcf3f33fcf00f
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c465t⟩
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  decide +kernel
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trl.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trr.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 14145508457
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f330fc3302ccc080c0303334cccd033c4ccf1303340302
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 14209508457
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1ccc40f1c0c4fcc00c43313c30ff03030f3000c0c3033c0ccc
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f300c03f000f3023c0b00330083cdcf340cdc03730dc334302
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 14273508457
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f300c03f000f3023c0b0033008002c0083cd03370cdcf34302
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 14337508457
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f302cf34c020c08f02
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc03fcc0c0c30f0f03f
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 14465508457
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf030c031cffc33cf0ccfc0300ccfcc333300fcc33c30000c330300ccc330f0
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03030fc330233f3403020fc080ccd3333400f130cc4cf3130334c3cd
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 14529508457
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc4300c0f03333f0cc3c33cf0cffc03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f0fc080c0300c08c3cd33f3433020333400cd30334cf31330c4c331003c4cccd
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 14593508457
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc310f030c031cffc33cf0ccfc0300ccfcc333300fcc33c30000c330300ccc330f0
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0c3f0fc0803020cc08000333f34cccd30f34c0cd33cc400f1033340002
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 14657508457
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc00cf02000cc030c0b3cd300b0cdcc340cd0f37302
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 14785508457
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc0c3f0333403020cc08c031003c43330000c330300c030c0cd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 14913508457
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc0c3f0333403020cc08c031003c43330000c330300c030c0cd
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 15105508457
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc43ccc300c4cc310c0303c0ccf3c333f0cffc030cc
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333400cd303340ccd33034c30d003c403f130034cf0d
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0fc080c33000fc030233f3430020f0083302
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 15169508457
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf030c031cffc33cf0ccfc0300ccfcc333300fcc33c30000c330300ccc330f0
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33030fc330233f3403020fc080ccd3333400f130cc4cf3130334c3cd
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 15233508457
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc310f030c031cffc33cf0ccfc0300ccfcc333300fcc33c30000c330300ccc330f0
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f030cc03330030833020fc080cc233f34cccd30f34c0cd33cc400f1033340302
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 15297508457
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0ccc3303ccf023008302cc08033
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0fcf3f33fcf03f
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 15364708457
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f0cc080f0e3033400f103fc433cd300c4300c0cf30f0f0000c3303000fc03331
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 15367908457
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c0310c0c433313c3c0300c000c330303c0c030cc
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc030e03c38003f0cf34300230034c0cd0c3343302
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 3 3 2 0x3300), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 15380708457
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030fff00c030f3f03f3c333f0cffc0f0f0cfcc330f0cf0c00030cc0c00c30cccc33cf0
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3f0203c383fcd0cf34cfcd0cc08cccd003c4c0cd33cc4cc3130cc433310fcc4c3cd
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 15399908457
noncomputable def c483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c4f0313c333f0cc300c7f0f00c033f030000c330303c3c3f00c
noncomputable def c483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c00d3033433f13cfc7f3f1003c4f0f10ccc4f331fccc7f0f1
noncomputable def c483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c483tll c483tlr
noncomputable def c483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf8f33e0cc08f302fcc0bf3cd3c00833cd3c337f0cd3cf37f002
noncomputable def c483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3fff0fff03f030fc3c3fffcf8303f03cf83f3e3fcf8f03f
noncomputable def c483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c483trl c483trr
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c483t⟩
theorem c483tll_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tll.values = true := by
  decide +kernel
theorem c483tlr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tlr.values = true := by
  decide +kernel
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c483tll c483tlr (by decide +kernel) c483tll_closed c483tlr_closed
theorem c483trl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483trl.values = true := by
  decide +kernel
theorem c483trr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483trr.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c483trl c483trr (by decide +kernel) c483trl_closed c483trr_closed
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 15403108457
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf331fc0c43331f00c7f0cc300c4f031fc033f0f00c033f030000c330303c3c0f0cc
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf37f3cdfc337c0cd3c33433cdf0034f3f1fcfc7f0f1003c4f0f10cfc4c0cd
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3e03cf83f3e3ccfbf3c20ccfbf33e0cf08f0c2fc308f302fc0083302fcc08f3c2
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f03cfcf33ffccfc3f3fff0fc3c3f3f0fff03f0c0fcf03f030fc333f
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 15412708457
noncomputable def c485tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0cf3c330f0cfcc0ff303c3c0fc30cccc0f030000c33030cf0c0f330
noncomputable def c485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c43c310f330c0310c0c4300c0f0333ff0ccfc0f3f03ffc030cc
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c485tll c485tlr
noncomputable def c485trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc334cccd30c34cf0d3033403f1300343f310ccc4cf31003c4cc0d
noncomputable def c485trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0fc08033e03cf830020f008cfcd30f3433cd0ff343302
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c485t⟩
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tll.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlr.values = true := by
  decide +kernel
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trl.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trr.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 15415908457
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa39bb1b0ab5826ec6c5ad609bb1b0002826ec6c2e2a000cd3178a800334c015609bb1b0b8a800034c046e000e6e311b80039b8000a0000c300000000180298a0000602a628000180c46e000268178a800034c
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5c0013ab92e2201baec5788806ebb15e220022ec715300037152e220022ec4008806ebb1c54c000103400000032810001376ca0405300002812ad639bb1b16b58e6ec6cc54c0000a040530003715
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22966365292) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa01b9868b8a800861a5e2a0021868ab5cddb5e1000b376d784055cddb5e15ad7376d784b88807375d5e22004dd74008807375d5af001ceae56bc0013ab9017001ceae4abc0073ab92e22004dd75788807375d
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16bc0dcc8d70170373235cabc0dcc8d72af0043235c0000dcc8970170043235d6bc010c8d72af039bb7180000e6edc6017039bb718abc026edc65e2a01b986805c026edc65af009bb7196bc0e6edc6
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 793093006874) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737660713657) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe6004c737026e00dc00200018000), (unpackWindows 15 3 5 0xb5e0abc00b85e2a5c5578897110022b5acab580abc54c02980028000), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22966365292) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 793093006874) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737660713657) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 16641508457
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc0cd0cc08c031000c330300c03000f1
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 17985508457
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0c33c33f03fc33303cc0c3000c30300cc30f0
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c733103c70f13f33fccfc30cccf333031
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302cf34c02f0080cdc33700d3fc7ff1cc343cd
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fff0300ff03f300fc03fc08003c00cf03
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 18049508457
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc40f1c3c433100c7031ccc4ccc3030f0c33c003030c0f303fc0fcc
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3c0c03fc00cf02000cc030c0b3cd300b0cdcc340cd0f37302
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 18113508457
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc370f1c0c733103c73f1
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c490tll c490tlr
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcf0300ff003cf08003300cf020c0b302c0083cdcf34002300b0c2
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 18177508457
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03fc0b3023c08003f00b3cd300b0cdcc340cd0f34302
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3f0c3c3cf0ffc3330c0c3c30cf030c0f303fc0fcc3
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffff3f03ff33ff0fc33f3cff0ff
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 18305508457
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c33330000c33030cf0c33f30
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c43c0c300c4300cccfc03ff0cffc00c0c
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34cccd00f3400f130cc40f3133cc4c0cd
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc33030fc0c3f0233f34330203c080c03
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 18369508457
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c33330cfcc03c30000c03030cc0c33c30
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c43c0cccfc33ff00c0300031
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c493tll c493tlr
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc33030fc0c00030cc083f020300c000230f34cfcd3033400f10303400cd333340302
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 18497508457
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3c73f1ccc4fccc0c40f13c30ff03030f3000c0c3033c0ccc
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f300c003c00cf03cc08c020c083cd03370cdcf34f02
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 18689508457
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033400f13c3c7f0f1fc030c031000c330300c033c031
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc0c3f0f0fcfc3f0ccccf3330cc08f302fcc0bf333
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 18817508457
noncomputable def c496tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c496tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c496tll c496tlr
noncomputable def c496trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf03330cfc333c0bf02f008302cc08033
noncomputable def c496trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ff03ff3cfff300fcc3f
noncomputable def c496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c496trl c496trr
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tll_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tll.values = true := by
  decide +kernel
theorem c496tlr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tlr.values = true := by
  decide +kernel
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c496tll c496tlr (by decide +kernel) c496tll_closed c496tlr_closed
theorem c496trl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trl.values = true := by
  decide +kernel
theorem c496trr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496trr.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c496trl c496trr (by decide +kernel) c496trl_closed c496trr_closed
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 18945508457
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff00c03330f0cf3c333f0cccc33f30000c33030cf0c000f0
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f100034c33133cc400f10f330c0310033030cc03330cc31
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcd00008c0cd33334c3cd30c340f0d03034cc0d00c34cf0d
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc3c330cccc3f330fc080033030083c020cc083033
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 19009508457
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33030fc0c330cc083f020ccccc3cd33f340ccd003c4c0cd333340302
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 19137508457
noncomputable def c499tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c70313330fccccc4ff03030f3000c0c3033c0f0c
noncomputable def c499tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0200cf302f0083023c083cdcf340cdc03730dc334c02
noncomputable def c499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c499tll c499tlr
noncomputable def c499trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff300ff3f3f3cc3f33fcc0f3c3ccf3330cfc33fccccf3
noncomputable def c499trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcf3f30ffc3ffcfccff
noncomputable def c499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c499trl c499trr
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c499t⟩
theorem c499tll_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tll.values = true := by
  decide +kernel
theorem c499tlr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tlr.values = true := by
  decide +kernel
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c499tll c499tlr (by decide +kernel) c499tll_closed c499tlr_closed
theorem c499trl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499trl.values = true := by
  decide +kernel
theorem c499trr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499trr.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c499trl c499trr (by decide +kernel) c499trl_closed c499trr_closed
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 20481508457
noncomputable def c500tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c000f0cc3c33330000c33030cf0c33f30
noncomputable def c500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c430cccffc0300c0f0303ccc
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c500tll c500tlr
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3f02000fc3c0233f3430020cc08cccd33c34c0cd3303400f100fc4c00d30c34c3cd
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c500t⟩
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tll.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlr.values = true := by
  decide +kernel
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 21761508457
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c0f0333cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f02030fcc3cd33f343302003c4c0cd330c4c33133cc4cccd
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 23105508457
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0003c330f0033c33330000c33030cf0c33f30
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c430cccffc0300c0f0303ccc
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd33c34c0cd33334cc0d003c403f130034c30d
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0303000fc3f020c0083c020cc0800c2
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 23169508457
noncomputable def c503tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c503tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdcfc700dcc370f10cc733103c43f1
noncomputable def c503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c503tll c503tlr
noncomputable def c503trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc23c080c2c3083020f373cd300b302
noncomputable def c503trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff303c00cc030c0cf03
noncomputable def c503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c503trl c503trr
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503tll_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tll.values = true := by
  decide +kernel
theorem c503tlr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tlr.values = true := by
  decide +kernel
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c503tll c503tlr (by decide +kernel) c503tll_closed c503tlr_closed
theorem c503trl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503trl.values = true := by
  decide +kernel
theorem c503trr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503trr.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c503trl c503trr (by decide +kernel) c503trl_closed c503trr_closed
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 23233508457
noncomputable def c504tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c504tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c504tll c504tlr
noncomputable def c504trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0c233083c2cc08f02c008c020c080c2
noncomputable def c504trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff303c00cc030c0cf03
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c504t⟩
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tll.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tlr.values = true := by
  decide +kernel
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trl.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trr.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 23297508457
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc083cdcf34c02cc340cdc3c73f1c0370cd
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c505tll c505tlr
noncomputable def c505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0c003c00cc0333083c23c080c2c30b3c2
noncomputable def c505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc33fccfc0ffcf0c03f030f0c30f0f03f
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trl.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505trr.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 23425508457
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c300c73ff0cf3c333f00c0333330cfcc00c30000c33030cf0c330f0
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0c3f0cc083f0200308cccd30f3400f130cc4cf3130334cfcd
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 23489508457
noncomputable def c507tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc03330cccc03c30000c03030cc0c33c30
noncomputable def c507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43c0c000c73ff0cc3c33cf0ccfc0300c
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c507tll c507tlr
noncomputable def c507trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd0333400f1330c4c33133cc400cd
noncomputable def c507trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0c0300c0c3f0233f3403020cc0800c2
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c507t⟩
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tll.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlr.values = true := by
  decide +kernel
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trl.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trr.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 23553508457
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303030fc00c20cc083f020000ccfcd00008cccd003c4c0cd30f340c02
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 23617508457
noncomputable def c509tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c509tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c509tll c509tlr
noncomputable def c509trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030b0c2330b302cf34c020c08f02
noncomputable def c509trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfcf03300c303cc0c03f
noncomputable def c509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c509trl c509trr
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c509t⟩
theorem c509tll_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tll.values = true := by
  decide +kernel
theorem c509tlr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tlr.values = true := by
  decide +kernel
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c509tll c509tlr (by decide +kernel) c509tll_closed c509tlr_closed
theorem c509trl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509trl.values = true := by
  decide +kernel
theorem c509trr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509trr.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c509trl c509trr (by decide +kernel) c509trl_closed c509trr_closed
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 23745508457
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c03f30cfcc03330000c33030cf0c33330
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c43c0c300c73ff00f3c33cf0ccfc0300c
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c510tll c510tlr
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc0c3300ccc3f020cc080f0200308cfcd00f34c3cd03334cf31003c4c0cd333340302
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 23873508457
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc033f0f30830c20330803330fc08cfcd0cc08cccd003c4c0cd30f3400c2
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 24065508457
noncomputable def c512tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0cc3c00cf0cf3c33330000c33030cf0c33f30
noncomputable def c512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc43ccc0c0303c0c0c330c031
noncomputable def c512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c512tll c512tlr
noncomputable def c512trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd33334c30d00fc4c00d33034cf0d
noncomputable def c512trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0333000fc3f020c0083c020cc0800c2
noncomputable def c512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c512trl c512trr
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c512t⟩
theorem c512tll_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tll.values = true := by
  decide +kernel
theorem c512tlr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tlr.values = true := by
  decide +kernel
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c512tll c512tlr (by decide +kernel) c512tll_closed c512tlr_closed
theorem c512trl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trl.values = true := by
  decide +kernel
theorem c512trr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trr.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c512trl c512trr (by decide +kernel) c512trl_closed c512trr_closed
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 24129508457
noncomputable def c513tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330ccf030330ccc0333ff00c0303c0ccf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c513tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c4c3f1303c4cf31003c40cf1330c73fcc300c73ccccfc3330ccccf30c331
noncomputable def c513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c513tll c513tlr
noncomputable def c513trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0b33020f0083002cc00b3c0230f34c0cd33334c30d30034cc0d33c34cfcd
noncomputable def c513trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33f030fc003f300fccc3fcf3080cc20f30830c2cfc0800c2cc3080333
noncomputable def c513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c513trl c513trr
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c513t⟩
theorem c513tll_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tll.values = true := by
  decide +kernel
theorem c513tlr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tlr.values = true := by
  decide +kernel
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c513tll c513tlr (by decide +kernel) c513tll_closed c513tlr_closed
theorem c513trl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513trl.values = true := by
  decide +kernel
theorem c513trr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513trr.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c513trl c513trr (by decide +kernel) c513trl_closed c513trr_closed
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 24193508457
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0c3f0fc0800c203308c3cd33f34c0cd33cc400f1333343302
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
