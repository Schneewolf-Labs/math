import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c459M : Machine 4 := unpackMachine4 718931437
noncomputable def c459tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00f303fcc3ff30fc0c0f330000c330303c0c3f330
noncomputable def c459tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc033f0ccfc0f3f0cf3c0fcf03c3c3f0f00f3c3fcf0
noncomputable def c459tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c459tlll c459tllr
noncomputable def c459tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccf0033cf0cf0333ccc0f0f03ccffc0fff0fffc3f03c
noncomputable def c459tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3ff3ccc3f0f0fc0fcf33f3cfccf00f3cf3cf0ff3c
noncomputable def c459tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c459tlrl c459tlrr
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c459tll c459tlr
noncomputable def c459trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3304fffcffff000c13cff3f3fc3f3f3fcfcccff33ffc
noncomputable def c459trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f34fccdff33403cdfc3343ccd0c33730cd3c3373ccd
noncomputable def c459trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c459trll c459trlr
noncomputable def c459trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccb3fcd3ff37ffcd03f37cfcdccf34f3cdfcf343fcd
noncomputable def c459trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3f03cfccf3f0fccff0e0f3c8f00e3cc3bc033
noncomputable def c459trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c459trrl c459trrr
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212220) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c459t⟩
theorem c459tlll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlll.values = true := by
  decide +kernel
theorem c459tllr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tllr.values = true := by
  decide +kernel
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c459tlll c459tllr (by decide +kernel) c459tlll_closed c459tllr_closed
theorem c459tlrl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlrl.values = true := by
  decide +kernel
theorem c459tlrr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlrr.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c459tlrl c459tlrr (by decide +kernel) c459tlrl_closed c459tlrr_closed
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trll.values = true := by
  decide +kernel
theorem c459trlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trlr.values = true := by
  decide +kernel
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c459trll c459trlr (by decide +kernel) c459trll_closed c459trlr_closed
theorem c459trrl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trrl.values = true := by
  decide +kernel
theorem c459trrr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trrr.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c459trrl c459trrr (by decide +kernel) c459trrl_closed c459trrr_closed
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212220) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 718931457
noncomputable def c460tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc03330cccc0f330c0cc0c330000c3303000cc3c330
noncomputable def c460tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c0ccf3333c3ccf0c33ccc0f0033cc0cf3c33c
noncomputable def c460tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c460tlll c460tllr
noncomputable def c460tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33040cc1c3304ccc1cc304f0c10030700c10c307f0c1
noncomputable def c460tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cccd033370ccd33334c0cdcf304fcc1ff307c0cd
noncomputable def c460tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c460tlrl c460tlrr
noncomputable def c460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c460tll c460tlr
noncomputable def c460trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccbc3320cccb333200ccb0332cf334fccdff334c332
noncomputable def c460trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ecf3c8fcf2ff3cbf0f20c3cb30f23c3c83cf2
noncomputable def c460trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c460trll c460trlr
noncomputable def c460trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc38330eccc38f30ec0c38c30e3c03bf00e00c3bc30e
noncomputable def c460trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccc0f3f00cc00f3c03cfc0f3
noncomputable def c460trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c460trrl c460trrr
noncomputable def c460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c460trl c460trr
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c460t⟩
theorem c460tlll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlll.values = true := by
  decide +kernel
theorem c460tllr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tllr.values = true := by
  decide +kernel
theorem c460tll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c460tlll c460tllr (by decide +kernel) c460tlll_closed c460tllr_closed
theorem c460tlrl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlrl.values = true := by
  decide +kernel
theorem c460tlrr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlrr.values = true := by
  decide +kernel
theorem c460tlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c460tlrl c460tlrr (by decide +kernel) c460tlrl_closed c460tlrr_closed
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c460tll c460tlr (by decide +kernel) c460tll_closed c460tlr_closed
theorem c460trll_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trll.values = true := by
  decide +kernel
theorem c460trlr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trlr.values = true := by
  decide +kernel
theorem c460trl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c460trll c460trlr (by decide +kernel) c460trll_closed c460trlr_closed
theorem c460trrl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trrl.values = true := by
  decide +kernel
theorem c460trrr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trrr.values = true := by
  decide +kernel
theorem c460trr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c460trrl c460trrr (by decide +kernel) c460trrl_closed c460trrr_closed
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c460trl c460trr (by decide +kernel) c460trl_closed c460trr_closed
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 718931477
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0033cf0cf3f330000c330303ccc3303c
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3373ccd3f337c0cd3ccf3f33c003043ccd
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cbf0f20f3cb30f2fc0c803320c3c8f0f2
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cfc033f03ccf30eff3c8f00efc03bf30e
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 718931497
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf0f03cfc0f0033c3ccc3f330000c33030fc0c3303c
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd3c337f0cd0f33400c1cccf0f33cfccf3c0cd
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333cc3bc0333c0cc3cf2ff33403320c3c8f00e
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3cf3cf33f3cff0f30c3cf30f33c3cfccf3
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 718931557
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cdcccf000c103307303c000c330303ccc0033c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf33cc3bc033f03cc3cf20f33403320c3c8f00e
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3f00), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 3278939217
noncomputable def c464tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0004c301cffc300013000433f0ccfc030f0000c33030cc3c03ff0
noncomputable def c464tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f013fc04cf01f3c043f01fcc040f010cc0733013cc070f01
noncomputable def c464tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c464tlll c464tllr
noncomputable def c464tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f370fcdc0f34c3cdf0f34c0cdf0337000d0030700c1c033403cd
noncomputable def c464tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc32f30cbf032030cb0c320c0cb3032f3f34c032f00c8f032
noncomputable def c464tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c464tlrl c464tlrr
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261889) c464tll c464tlr
noncomputable def c464trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc83f320cccb33323cccb033230ccbfc32cf0c8fc3200ccbc332
noncomputable def c464trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff23c038f3f2fcfc8fff2cc3c8f0f23fccbff320c3cbf0f2
noncomputable def c464trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c464trll c464trlr
noncomputable def c464trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff3bc033ff03bf0cefcf383c0ecf038cc0e0303b0c0ef3038fc0e
noncomputable def c464trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cff3f3fcf33f003fc0cf03ccf0f33c0cccc333f0ccccf33
noncomputable def c464trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c464trrl c464trrr
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c464t⟩
theorem c464tlll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlll.values = true := by
  decide +kernel
theorem c464tllr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tllr.values = true := by
  decide +kernel
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c464tlll c464tllr (by decide +kernel) c464tlll_closed c464tllr_closed
theorem c464tlrl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlrl.values = true := by
  decide +kernel
theorem c464tlrr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlrr.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c464tlrl c464tlrr (by decide +kernel) c464tlrl_closed c464tlrr_closed
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261889) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trll.values = true := by
  decide +kernel
theorem c464trlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trlr.values = true := by
  decide +kernel
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c464trll c464trlr (by decide +kernel) c464trll_closed c464trlr_closed
theorem c464trrl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trrl.values = true := by
  decide +kernel
theorem c464trrr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trrr.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c464trrl c464trrr (by decide +kernel) c464trrl_closed c464trrr_closed
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 4558939217
noncomputable def c465tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc301f0c0403010ffc33ff0c0c0730f00cfc33030000c030300c3c333f0
noncomputable def c465tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0304ff010fc073f01ffc070f0133c07f301ccc04f30103c07cf01
noncomputable def c465tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c465tlll c465tllr
noncomputable def c465tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x32c00c8cfcd03f370fcdf3f3703cd30f37c0cdc0334c0cd00f37c3cd
noncomputable def c465tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033230ccbfc32cf0c8fc3200cc8cc32f30c80c323c0cbf032c30c83c32
noncomputable def c465tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c465tlrl c465tlrr
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c465tll c465tlr
noncomputable def c465trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f23cfcb30f2ffcc830f23c3c83f32cfcc8f3320cccb3332fccc8ff32
noncomputable def c465trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c0e3f03bcc0ec3038cc0e0f038f00efc038000e3ffcbfff2c00380c0e
noncomputable def c465trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c465trll c465trlr
noncomputable def c465trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333c0ccc0033c3f3bffcef00cf03cefcf3bf0ce0033b00ce00f380fce
noncomputable def c465trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcff3f3c03cf0033fc0cff0f3fcf330003f0f33f0ccc0f3333ccfc00f
noncomputable def c465trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c465trrl c465trrr
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c465t⟩
theorem c465tlll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlll.values = true := by
  decide +kernel
theorem c465tllr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tllr.values = true := by
  decide +kernel
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c465tlll c465tllr (by decide +kernel) c465tlll_closed c465tllr_closed
theorem c465tlrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrl.values = true := by
  decide +kernel
theorem c465tlrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlrr.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c465tlrl c465tlrr (by decide +kernel) c465tlrl_closed c465tlrr_closed
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trll_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trll.values = true := by
  decide +kernel
theorem c465trlr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trlr.values = true := by
  decide +kernel
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c465trll c465trlr (by decide +kernel) c465trll_closed c465trlr_closed
theorem c465trrl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrl.values = true := by
  decide +kernel
theorem c465trrr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trrr.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c465trrl c465trrr (by decide +kernel) c465trrl_closed c465trrr_closed
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 5838939217
noncomputable def c466tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c04c3010ffc33ff000c0730f00cfc33030000c030300c3c333f0
noncomputable def c466tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc07ff01f3c043f01cfc040f01c3c04f3010cc073301fcc04cf01
noncomputable def c466tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246529) c466tlll c466tllr
noncomputable def c466tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f34cfcd30f37c3cd03f37c0cd00f3700cdc030400cd3033703cd
noncomputable def c466tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccbc332ff0c80332c0cc83c32cf0c8cc32030cb0c32f30c8fc32
noncomputable def c466tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249805) c466tlrl c466tlrr
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c466tll c466tlr
noncomputable def c466trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c8f3f20c3cb30f23c3cb3f323fccbf332cccc8f3320fccbff32
noncomputable def c466trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f03bfc0ef30383c0ecf0380c0ec3038f00e3ffcbfff2fc038cc0e
noncomputable def c466trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c466trll c466trlr
noncomputable def c466trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ccccf3330ccfc33303ccfc03300ccc0033fcf3bffcec00cf0333
noncomputable def c466trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f3fcfcfc0f3fc3cf03f3f00cff033fc00f0003f000f0033c03cf
noncomputable def c466trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249651) c466trrl c466trrr
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c466t⟩
theorem c466tlll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlll.values = true := by
  decide +kernel
theorem c466tllr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tllr.values = true := by
  decide +kernel
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246529) c466tlll c466tllr (by decide +kernel) c466tlll_closed c466tllr_closed
theorem c466tlrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrl.values = true := by
  decide +kernel
theorem c466tlrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrr.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249805) c466tlrl c466tlrr (by decide +kernel) c466tlrl_closed c466tlrr_closed
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trll.values = true := by
  decide +kernel
theorem c466trlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trlr.values = true := by
  decide +kernel
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c466trll c466trlr (by decide +kernel) c466trll_closed c466trlr_closed
theorem c466trrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrl.values = true := by
  decide +kernel
theorem c466trrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrr.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249651) c466trrl c466trrr (by decide +kernel) c466trrl_closed c466trrr_closed
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 9678939217
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc040f010cc04f001fc004f3010ffc033f0ccfc030f0000c33030cc3c33ff0
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3200cc8cfcdf0f340fcdf3f37c0cd00f3400c13fc07ff0130334c3cd
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc0efc3383c0efc0380c0e3f038fff20c038f0f20fcc830f23cfc8f00e
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc00f33ccfcf33f033cc333f0ccfc033fff38c03300ccc0f33
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcf0fc300), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 10958939217
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff010fc04ff01fcc0433013cc040f010ffc033f0ccfc030f0000c33030cc3c33ff0
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc8f332030c8f032fc0c8033233f37c3cd03f3403cd30337c0cd30f37cfcd
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc0e030383c0e3c038fff2fffcbf00e3cfc8f0f2fc3cbff320fcc8ff320c3cbf3f2
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f3fcfcff003ccf33f3ccfc0cff0ccc033330ccfffcefc33bf3cef00cc0f33
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 6 3 2 0xfcf0fc300), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 12238939217
noncomputable def c469tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5557434d384c0f55d4d34e1303d57400d384c1555d0034e1303d57434d384c1555d000021303d574000384c15289000003000000000000c00f289000003003d574000084c1555d0000e130
noncomputable def c469tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x156110d34d3780184534d34de006110d34d3781d84434d34de0f6110d34d3781d84400d34de0f6110034d3781d84400034de156110000d3780184400d34de156110034d378
noncomputable def c469tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375334192341296) c469tllll c469tlllr
noncomputable def c469tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf55500379a295555400de68a473ca0000de25555280003789401cf00379a29000016596100400005965961d3d84534d34de156114d34d378000000003100400007965961d
noncomputable def c469tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x155580d34de450006134d3791401d80d34de451cf6034d37914f5580d34de453d56000d3791555580034de450001de59658f4000785e5963d0076000d3791400180d34de45
noncomputable def c469tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31564600893) c469tllrl c469tllrr
noncomputable def c469tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 129816681829240) c469tlll c469tllr
noncomputable def c469tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x55555e596595401cf85e596550073de596595473d5796596553d555e596595473d5596596553d5556596595555584d34de451cf6134d37914f5584d34de450073d65965955555559659655
noncomputable def c469tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x155550e1796550073d385e595401cf0e1796551cf54385e5954f5550e1796551cf54085e5954f555021796553d55617965955555585e596550073c085e5955555502179655
noncomputable def c469tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127360911644245) c469tlrll c469tlrlr
noncomputable def c469tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x73d54d379a613d55534de698400004d379a610001d34de698401cf4d379a611cf5434de6984f5550d379a613d555385e595555554e1796550001c34de698555550d379a61
noncomputable def c469tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x73d54d385e753d55534e179d473d50d385e753d55434e179d555550d385e751cf5400e179d4f55500385e751cf54002179d4f55500085e7555554002179d5555500385e75
noncomputable def c469tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375299832781409) c469tlrrl c469tlrrr
noncomputable def c469tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127359975396949) c469tlrl c469tlrr
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2028519874117) c469tll c469tlr
noncomputable def c469trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1cf540003293873d50034ca4e00001379a607800070de6983e0001d379a60f800070000cf120001d65963c4800004de687020000000c41c080000596107020073c00002838000779658f12
noncomputable def c469trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x73d55965955a3d55565965568f5554de6985655555379a615801cf5965955a55554379a615801cf4de698561cf5534d3293873d50de698563d554379a615873d54de69856
noncomputable def c469trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127358886791758) c469trlll c469trllr
noncomputable def c469trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf5550217955a55554085e5568f55585e5955a555561796556873d50217955a55555e596556801cf85e5955a0073de596556873d57965955a3d555e596556873d585e5955a
noncomputable def c469trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1cf4d34d57a3d554002155e800074d378f6a0073c00d355e801cf0d34d57a3d555385e556955554e17955a3d554385e556955550e17955a1cf55385e556800070d378f6a
noncomputable def c469trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127358901654874) c469trlrl c469trlrr
noncomputable def c469trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375300037121370) c469trll c469trlr
noncomputable def c469trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5555534d32a1873ca000009035555400032a1955550034ca865555434d32a18f5554d38557a5555534e155e8f5550d38557a3d55400e155e955550038557a5555434e155e9555500000a86
noncomputable def c469trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf5550d331d2b5555434cc74acf55500331d2b5555400cc74ac73d50d331d2b3d554000c74ad555500031d2b3d5280000303d554a00000c0f1cf54000c74ac73d500331d2b
noncomputable def c469trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375251292653827) c469trrll c469trrlr
noncomputable def c469trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1554a4d34cc4f0076000de45acf54a0d34cc4f5552834d3313cf54a4d34cc4f555280003313cf54a0034cc4f3d55534cc74ad55554d331d2b3d5280003313d554a0034cc4f
noncomputable def c469trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf5584d37916b5556134de45ac00184d37916b0076134de45ac73d84d37916b1cf6034de45acf5580d37916b5556000de45ac00180d37916b0076034de45ad55580d37916b
noncomputable def c469trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269758309568875) c469trrrl c469trrrr
noncomputable def c469trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127359960423723) c469trrl c469trrr
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375298537837946) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 375299832831605) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x4d38434e10038400214e178385e0217934de0d37800de85e59e5965965934d30d34c00d30000c0000), (unpackWindows 13 3 6 0x155583d56073d800760001855554f5551cf5401cf5552873ca0001c0000), c469t⟩
theorem c469tllll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tllll.values = true := by
  decide +kernel
theorem c469tlllr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlllr.values = true := by
  decide +kernel
theorem c469tlll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375334192341296) c469tllll c469tlllr (by decide +kernel) c469tllll_closed c469tlllr_closed
theorem c469tllrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tllrl.values = true := by
  decide +kernel
theorem c469tllrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tllrr.values = true := by
  decide +kernel
theorem c469tllr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31564600893) c469tllrl c469tllrr (by decide +kernel) c469tllrl_closed c469tllrr_closed
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 129816681829240) c469tlll c469tllr (by decide +kernel) c469tlll_closed c469tllr_closed
theorem c469tlrll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrll.values = true := by
  decide +kernel
theorem c469tlrlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrlr.values = true := by
  decide +kernel
theorem c469tlrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127360911644245) c469tlrll c469tlrlr (by decide +kernel) c469tlrll_closed c469tlrlr_closed
theorem c469tlrrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrrl.values = true := by
  decide +kernel
theorem c469tlrrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrrr.values = true := by
  decide +kernel
theorem c469tlrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375299832781409) c469tlrrl c469tlrrr (by decide +kernel) c469tlrrl_closed c469tlrrr_closed
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127359975396949) c469tlrl c469tlrr (by decide +kernel) c469tlrl_closed c469tlrr_closed
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2028519874117) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trlll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trlll.values = true := by
  decide +kernel
theorem c469trllr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trllr.values = true := by
  decide +kernel
theorem c469trll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127358886791758) c469trlll c469trllr (by decide +kernel) c469trlll_closed c469trllr_closed
theorem c469trlrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trlrl.values = true := by
  decide +kernel
theorem c469trlrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trlrr.values = true := by
  decide +kernel
theorem c469trlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127358901654874) c469trlrl c469trlrr (by decide +kernel) c469trlrl_closed c469trlrr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375300037121370) c469trll c469trlr (by decide +kernel) c469trll_closed c469trlr_closed
theorem c469trrll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrll.values = true := by
  decide +kernel
theorem c469trrlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrlr.values = true := by
  decide +kernel
theorem c469trrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375251292653827) c469trrll c469trrlr (by decide +kernel) c469trrll_closed c469trrlr_closed
theorem c469trrrl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrrl.values = true := by
  decide +kernel
theorem c469trrrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrrr.values = true := by
  decide +kernel
theorem c469trrr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269758309568875) c469trrrl c469trrrr (by decide +kernel) c469trrrl_closed c469trrrr_closed
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127359960423723) c469trrl c469trrr (by decide +kernel) c469trrl_closed c469trrr_closed
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375298537837946) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 375299832831605) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 16078939217
noncomputable def c470tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x3a89e0054d5ad8432258014e26b210c89629c389ac843225b870e26b200104e0019b5a9000000000000180078c120000006000e58e80000cd9210c8960000a9aa8
noncomputable def c470tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x1b5ab8c10438f18000032425001c7800648a0c4000000000308010ea27b871356b60010862a6ad7ee800421b89ab5fba20c44600000140d
noncomputable def c470tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16477155027147480) c470tlll c470tllr
noncomputable def c470tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0xe8608a70c9844400021356bf5d0d0e8608014a98444000200cdad5c9d00003833690f1640072c0019b48754306200002952340000f356ba78a1
noncomputable def c470tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0xe864387135b4b43a1900054d6d2d0e8640a7135b4b4007422a6b66921430620014e194750c18829c38651d430623870e1947400742e26b66921
noncomputable def c470tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 16352134969843985) c470tlrl c470tlrr
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 48849891393) c470tll c470tlr
noncomputable def c470trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x71e00000180e00000000610380800000b57180e02000003f5c603808007502a6ad753d831238014e1c4d60c48e29c38713583123b870e1c4d400750e26ad753d
noncomputable def c470trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x1d08336b60ae80000f35b3450860e86080066e22d80000e6d6ae4262000001b4878807800000b5d3c201e00003832450b0f80000eb5fae4262
noncomputable def c470trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 962072878610) c470trll c470trlr
noncomputable def c470trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x803369139ec0072c001923a534306200000d19bc00742e193091060e8608a9ab623f83a182e26ad88fe001d08a54c2441838f18000001203
noncomputable def c470trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x84d5aea1bcc007502a6b69ed3001d4389ada7b4c3a19029c3296c3430620a71363add0c188e1c4d8eb70e8640014aa5b0c3a190e1c3296c3
noncomputable def c470trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 75462231882305207) c470trrl c470trrr
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 127763847545530) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 147573014706942261) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 7 0x70e268a713400a9b356bf9ab5d3870e053870005387135b0a9ad9c386429c325afd71b5ab9c4d5a2a6ad066d68014a819b480019b000c90000280000600000), (unpackWindows 11 3 7 0x743210c1881d0c1001d4000e840072c00010001c7871e300000e00000), c470t⟩
theorem c470tlll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlll.values = true := by
  decide +kernel
theorem c470tllr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tllr.values = true := by
  decide +kernel
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16477155027147480) c470tlll c470tllr (by decide +kernel) c470tlll_closed c470tllr_closed
theorem c470tlrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrl.values = true := by
  decide +kernel
theorem c470tlrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrr.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 16352134969843985) c470tlrl c470tlrr (by decide +kernel) c470tlrl_closed c470tlrr_closed
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 48849891393) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trll.values = true := by
  decide +kernel
theorem c470trlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trlr.values = true := by
  decide +kernel
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 962072878610) c470trll c470trlr (by decide +kernel) c470trll_closed c470trlr_closed
theorem c470trrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrl.values = true := by
  decide +kernel
theorem c470trrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrr.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 75462231882305207) c470trrl c470trrr (by decide +kernel) c470trrl_closed c470trrr_closed
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 127763847545530) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 147573014706942261) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
