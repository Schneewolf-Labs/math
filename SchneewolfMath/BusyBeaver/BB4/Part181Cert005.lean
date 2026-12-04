import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c730M : Machine 4 := unpackMachine4 571437277
noncomputable def c730tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0303c0ccf030f00c0c033300cfc03333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c730tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc3f333fccc0f330f0ccfc3333ccc0c330ff0cffc33f30cccc30f30ccfc3330cc
noncomputable def c730tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261132) c730tlll c730tllr
noncomputable def c730tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcdf0f34cfcdf3337c0cd33334c3cd003c4ffccfff303fcc3cf33f3cccff30c0cd
noncomputable def c730tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf23c3cbf0f20c3c8c0f2f03cb30f2f3ccbc33233ccbcc32f00c8cc3230cc800f2
noncomputable def c730tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c730tlrl c730tlrr
noncomputable def c730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c730tll c730tlr
noncomputable def c730trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff233fcbcff2fcfcb33f23cfc80ff2f0fc803f230fc8fcf20f3cb3cf2ff3c833f2
noncomputable def c730trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3e30cfbc33e3f0f83c3ecf0fbfc3e330f8303e030f8c03e3ffcbfff2f00fbcc3e
noncomputable def c730trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c730trll c730trlr
noncomputable def c730trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fe0cffb33fe30ffbccfe00ffbc3fefc3fb30fe3c3fbc0fe003f8c0fe0c3f8ccfe
noncomputable def c730trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff03cfc0cff03fcc0f33033cc0c3f03ffffb3ffe3fffbcffe03ff8cffe0fff83303
noncomputable def c730trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c730trrl c730trrr
noncomputable def c730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c730trl c730trr
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c730t⟩
theorem c730tlll_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlll.values = true := by
  decide +kernel
theorem c730tllr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tllr.values = true := by
  decide +kernel
theorem c730tll_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261132) c730tlll c730tllr (by decide +kernel) c730tlll_closed c730tllr_closed
theorem c730tlrl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlrl.values = true := by
  decide +kernel
theorem c730tlrr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlrr.values = true := by
  decide +kernel
theorem c730tlr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c730tlrl c730tlrr (by decide +kernel) c730tlrl_closed c730tlrr_closed
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c730tll c730tlr (by decide +kernel) c730tll_closed c730tlr_closed
theorem c730trll_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trll.values = true := by
  decide +kernel
theorem c730trlr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trlr.values = true := by
  decide +kernel
theorem c730trl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c730trll c730trlr (by decide +kernel) c730trll_closed c730trlr_closed
theorem c730trrl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trrl.values = true := by
  decide +kernel
theorem c730trrr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trrr.values = true := by
  decide +kernel
theorem c730trr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c730trrl c730trrr (by decide +kernel) c730trrl_closed c730trrr_closed
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c730trl c730trr (by decide +kernel) c730trl_closed c730trr_closed
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 827437277
noncomputable def c731tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c4ccc00c0c30f033ccc
noncomputable def c731tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb03233c80cdf3c4ff1ffc70cd
noncomputable def c731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c731tll c731tlr
noncomputable def c731trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3fb03ecfc8ff2ffc8c3e
noncomputable def c731trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfffe0ffb3fe3ff8333
noncomputable def c731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c731trl c731trr
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c731t⟩
theorem c731tll_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tll.values = true := by
  decide +kernel
theorem c731tlr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tlr.values = true := by
  decide +kernel
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c731tll c731tlr (by decide +kernel) c731tll_closed c731tlr_closed
theorem c731trl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731trl.values = true := by
  decide +kernel
theorem c731trr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731trr.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c731trl c731trr (by decide +kernel) c731trl_closed c731trr_closed
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 891437277
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203370cdc0cbccc03c7c0c00c0c3033330f1
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccf0fe0ccf333c0f8c3ecfc8ff2ffc80fe
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 1083437277
noncomputable def c733tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccccc30f30c0c330f00c000c33030cc030330c
noncomputable def c733tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cbc0cd300c800f1f33303ccccf330c0cd
noncomputable def c733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52428) c733tll c733tlr
noncomputable def c733trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2f33c83cf2cf3c80cf2f03c830f2cc3c8ccf2
noncomputable def c733trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cccc3333cccccc33e0c0f8033ec0cf800fe
noncomputable def c733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c733trl c733trr
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c733t⟩
theorem c733tll_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tll.values = true := by
  decide +kernel
theorem c733tlr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tlr.values = true := by
  decide +kernel
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52428) c733tll c733tlr (by decide +kernel) c733tll_closed c733tlr_closed
theorem c733trl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trl.values = true := by
  decide +kernel
theorem c733trr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733trr.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c733trl c733trr (by decide +kernel) c733trl_closed c733trr_closed
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 1211437277
noncomputable def c734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0c33c0ff000c0c303cc0c0c
noncomputable def c734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb3cdc0cb33203370cdff300f1c3c43cd
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c734tll c734tlr
noncomputable def c734trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03fb03e30fb33ecfc8ff233cbcf20fcbff2
noncomputable def c734trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33cff8ffe33fbcfe0ffbffe
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c734t⟩
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tll.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tlr.values = true := by
  decide +kernel
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734trl.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734trr.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 2619477277
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03c70f1c3f4cccf333c3000c0c30f033031
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c0fec0f8c3ec3fb3f23fcbcf230c8cf20fcbff2
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 15419477277
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03c70f1c3f4cccf333c3000c0c30f033c31
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0fec0f8c3ec3fb3f23fcbcf2f0c8cf20fcbff2
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 123517277
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2c0c80f203f40f1c3c70fd33300ccc330c0c00c0c30f033ccc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc30f0c0fec3fb3c3c0fbff200fb3f2f3c83f23fc8c3e
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 1) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 187517277
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203f70fdc0cbccc03c7c0c00c0c3033330f1
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0fe0f0f3c3c0f8c3ecfc8ff2ffc80fe
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 1) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 251517277
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203f70fdc0cbccc03c7c0c00c0c3033330f1
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0f0fe0f0f3c3c0f8c3ecfc8ff2ffc80fe
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 443517277
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c4c0fdcc3333f0c0c33000f1f3c330f0c33c30f00c000c3303003c303f0c
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0cf3c3c03f8303e003f833c3f0fcb03f230fcb30f2f00c830f200fc8c03e
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 571517277
noncomputable def c741tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33030cccc330f0ccfc030ff0c000c330303c033ff0c
noncomputable def c741tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcc3cf33f3cc0ff3033cccf330fcccff33333cc
noncomputable def c741tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c741tlll c741tllr
noncomputable def c741tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf2cc3c8f0f2fc3cbc032fff3000f1f03f430f2
noncomputable def c741tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2ccfc8f3f2fcfcbc3f23f3cbfcf200fc833f2
noncomputable def c741tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c741tlrl c741tlrr
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c741tll c741tlr
noncomputable def c741trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3ef00f8303e33cfbfff20ffcb3ff23ffc8c03e
noncomputable def c741trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccfef03f80cfe333f800fecfcf8ff3effcf8c0fe
noncomputable def c741trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c741trll c741trlr
noncomputable def c741trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fef0ff833feccff803fecf3f8fcfeff3f8c3fe
noncomputable def c741trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c33fffbfffe3cf0c3ffe03ff8cffef3ffb3ffe
noncomputable def c741trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c741trrl c741trrr
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249842) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c741t⟩
theorem c741tlll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlll.values = true := by
  decide +kernel
theorem c741tllr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tllr.values = true := by
  decide +kernel
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c741tlll c741tllr (by decide +kernel) c741tlll_closed c741tllr_closed
theorem c741tlrl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlrl.values = true := by
  decide +kernel
theorem c741tlrr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlrr.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c741tlrl c741tlrr (by decide +kernel) c741tlrl_closed c741tlrr_closed
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trll_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trll.values = true := by
  decide +kernel
theorem c741trlr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trlr.values = true := by
  decide +kernel
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c741trll c741trlr (by decide +kernel) c741trll_closed c741trlr_closed
theorem c741trrl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trrl.values = true := by
  decide +kernel
theorem c741trrr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trrr.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c741trrl c741trrr (by decide +kernel) c741trrl_closed c741trrr_closed
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249842) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 763517277
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203f70fdc0cbccc03c7c0c00c0c3033330f1
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0fe0fcf3f3c0f8c3ecfc8ff2ffc80fe
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 891517277
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb03203f70fd33c80f13f33fcc333003030c3c0cf3330f1
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3fffb3fe3ff83f3f3fb0fe33f8c3effcb03e03f83fe
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 1083517277
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3cbc0320c3c800f13ff33ffccf03f7f3ccfc330f3ccfc0300030cc0c0f00c0c3303fcc
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f3f0ff8f3f3f03f8303e003f8c3fe300f8fff2fffcbf3f200fc8f3f20ffcbc03e
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 1211517277
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf2c3f70f103f7032ff33ccc3f33c0c00c0c3033300f1
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccffefffb3f30ff80fec3fb03e3fcbff230fb3fe
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 1339365297
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec03cc3e3fcbff203fb0f10fcbccc00c0ccc03c73f2
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 2619381297
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1c037ccc00c3c303330031
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f80fec3f8ff230c83f2cfcbff2
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 2619397297
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13337ccc00c3c303330031
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 2619421297
noncomputable def c749tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae638c6340059c6318d0016601c6340eb980718d0016638c6340059d2348b0000e0026cf00598e348b0000000006030538000180016718d22c2db980038d0
noncomputable def c749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x148d1856d828003a1d00014650a04f6c0074615000118d1854f6c00002810000000ca04059c6918d0016748c6340eb9d2318d03ae71a46340000468c281
noncomputable def c749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011941054672) c749tll c749tlr
noncomputable def c749trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ec3a3378407b0e3466d01d748c6934002c691a4d000f1a31764002c631a4d01d718c69340028e31a4d000f18d18b4f6d8071a4d01d638c6934002d231a4d
noncomputable def c749trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb1a3274807b0000c2701d718d26c8002d2349b201d748d26c80028e349b201d638d26c80000009796000004bce08002800048e3db601d26c8002c6349b2
noncomputable def c749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3127407281026) c749trl c749trr
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73976349) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x52348c6838d003a4691a46318c471880718d1800240018000), (unpackWindows 8 3 5 0x3db67b6007b00eb000f6c140028000), c749t⟩
theorem c749tll_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tll.values = true := by
  decide +kernel
theorem c749tlr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tlr.values = true := by
  decide +kernel
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011941054672) c749tll c749tlr (by decide +kernel) c749tll_closed c749tlr_closed
theorem c749trl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trl.values = true := by
  decide +kernel
theorem c749trr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trr.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3127407281026) c749trl c749trr (by decide +kernel) c749trl_closed c749trr_closed
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73976349) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 2619437297
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcb0f13337ccdf33003100c3c3033300f1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f03fb0fe3fcbff230fb00f
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 2619461297
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3df33003100c3c303333c31
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3e03fb0fecfc8ff230cbc320fcbff2
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 2619469297
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc83fd30c8cfd00f40fdf3f40f1ff30031f330030f0c0ccc3f330f1
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc03f0cf3ff83fecffbffe33f80fec3f8c3e3fcbff2f0fbcfe
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 2619477297
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdf33003100c3c303333031
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03fb0fec03fff20fcb3f23fc8c3e
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 2619493297
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30cccf3303ccc3c03f000c3c3003c33f0
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ff1ffc403dc3c43f1ff3003103c73f1
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fbff230f80fe0fcb3f2f3f43fd30c8ff2
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3ffbffef3f83fecffb00f
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 2619501297
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff3003103c7ccc00c3c303330fcc
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff403dcfc4ff1ffc40fd
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30feffc8c3e03fb3f2fff4c320fc8ff2
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cffef3f83fecffbffe
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 3899381297
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c400dc037ccc00c7c3000c0c3033300f1
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec03fff230f80fe0fcb3f2f33403230c8ff2
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 3899397297
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc337ccc00c0c3033300f1
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f0fe003cc3ecfc8ff2ffc80fe
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 3899461297
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cccf0c7c3000c0c3033300f1
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec03fff230f80fe0fcb3f2f3f4032f0c8ff2
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 3899469297
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 3899477297
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40fdc3f7ccc00c0c3033300f1
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fec03fff20fcb3f23fc8c3e
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 3899509297
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 5563365297
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e3fcbff20fc8cf1f3c73f203c4fccff30ccc00c3030f3330f1
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03c003003c0cf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 6203365297
noncomputable def c763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f13f33fcc333003003c30f0f3330f1
noncomputable def c763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00f00cc00f033cffe0ffb3fe33f8c3e03fb0fef3fbffe
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  decide +kernel
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 7739381297
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d03340f1c3c400d3333ccc00c0c30f0c0031
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec03fff230f80fe0fcb3f23337ccd30c8ff2
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 7739397297
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3e03f800f03c40cd00c0c3033303f2
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 7739413297
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03f30f30f8f3e03f80f1033433000c0c3033303f2
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 7739429297
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3330fcc03c4cf000c0c303cc0ff0
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cf3e0cc83f230f80fe
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 7739461297
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc3e03fbc3233f7cfd0fcbc3d03c4c3d333003030c3c30f0c40fd
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 7739469297
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc8c3e03f80f100c0c3033300fd
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 7739493297
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10fc40fd0fc0ccc00c0c303cc0fcc
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3fe3cf80fe33f8ffe
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 7739501297
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f103f4ccc00c0c303cc0fcc
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3fe3cf80fe33f8ffe
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 7739509297
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc8c3e03f80f100c0c3033300fd
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 9019381297
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d3337c3103c70f1f33003100c3c303330c31
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3e03fb0fecfc8ff230cbc320fcbff2
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 9019397297
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec03c3f2f337c3230fbc3103c4ccc00c3c3030c4ccd
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 9019421297
noncomputable def c775tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034030d030c43c31003c43ccc000c7fff0fcfc0fff00c3303031
noncomputable def c775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c775tll c775tlr
noncomputable def c775trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0320f0c8ffcd3cf343fcd0c0c83ccd3f33430cd03c343f0d3c33433cd
noncomputable def c775trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c3ccf0f003f8c00f3303c03f20c0f83f320ccc8f3323fcc83c3e
noncomputable def c775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c775trl c775trr
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c775t⟩
theorem c775tll_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tll.values = true := by
  decide +kernel
theorem c775tlr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tlr.values = true := by
  decide +kernel
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c775tll c775tlr (by decide +kernel) c775tll_closed c775tlr_closed
theorem c775trl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trl.values = true := by
  decide +kernel
theorem c775trr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775trr.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c775trl c775trr (by decide +kernel) c775trl_closed c775trr_closed
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 9019429297
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cd3cf343c310f3303031003c7f3f0fffc3f0f0000c3f030ff3c030cc
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c3ccf0f003f80cfe3003c303e0ccf8ff323c0c8f33200fc83f3e
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 9019461297
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb00f0fcbcfdf0c8c3ef0f7c3103c4ccc00c3c3030c4cfd
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 9019469297
noncomputable def c778tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcaf2005974400380165d13af200597472bcb66da4c000ed9b6930ebcb66da4c0000000ca04ebca5eda4ccaf200268f0003a5eda4c000e00268d000000001803af200006032bc80001803af200268f32bca5eda4c
noncomputable def c778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25ed99ecae200012380000009696000a00012380003db3382000136cce08eb8800048e5e56000e3972bcb6765d101d6000e394003b6765d13af297d97472bca5f65d13af2d9d9744000012d382
noncomputable def c778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 979330513) c778tll c778tlr
noncomputable def c778trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1795812fcda5e560003368075812fcda5e560025f1b2bccdb36ae01d60025f180758000cda000f36cdab8ebcbdb36aecaf2f6cdabb2bc812f6ae000e04bdab8ebc812f6ae000ef6cdab8ebccdb36ae
noncomputable def c778trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x179a4db3b375e68f6cecdc07a4db3b375e6804becdd79a0000b2701e804becdc07a3db3b375e56d9b6799795a5ed9e601d6d9b6799795cdb3cda5e56f6cf368075cdb3cda01d697b679807a0000b27
noncomputable def c778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31605865690) c778trl c778trr
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57072030) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x136cded9812f6cda97b40048000), (unpackWindows 6 3 5 0x32bc9d795e5603ac0038000), c778t⟩
theorem c778tll_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tll.values = true := by
  decide +kernel
theorem c778tlr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tlr.values = true := by
  decide +kernel
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 979330513) c778tll c778tlr (by decide +kernel) c778tll_closed c778tlr_closed
theorem c778trl_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trl.values = true := by
  decide +kernel
theorem c778trr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778trr.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 2) c778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31605865690) c778trl c778trr (by decide +kernel) c778trl_closed c778trr_closed
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 2) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57072030) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 9019509297
noncomputable def c779tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36dd800a6c10000000ca04edd800a6c13b76fabed536dd8e6fb54000efabed536ddbeafb54000e39bed50edd800384cdb76000e1336dd800018000000000600edd8000180000e0026cf0edd8e6fb54
noncomputable def c779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x25e580000e6fa9e000157d4e08000012f382000137d4e08002800048e01da000e7b4eddbeb86d9db76fae1b676dd8e786d9000e39e1b64edd8e786d9000efae1b65bb680039ed
noncomputable def c779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939624153) c779tll c779tlr
noncomputable def c779trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6eda01cf788076cdf5de201da0003788eddd5f57b6db7757d5ed80768073de2db7737d5ed8003cdf57b63b7737d5ed8edd80737b66eda00036a800380737b6db7601cded8003d5f57b6
noncomputable def c779trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ed57d70fdbbb55f5c3f01ed37d70fc07b0073c3f6eec01cf0fdbbb4df5c3f6ee0000143c076beafaee6edafabebb80768e6faee01db57d7789bb6d5f5de26eda39bebb807b0000c27
noncomputable def c779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1904497090018) c779trl c779trr
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65731230) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xabeb37d4039beaf1cde00240018000), (unpackWindows 6 3 5 0x36dd9dbb6eda03b40038000), c779t⟩
theorem c779tll_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tll.values = true := by
  decide +kernel
theorem c779tlr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tlr.values = true := by
  decide +kernel
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939624153) c779tll c779tlr (by decide +kernel) c779tll_closed c779tlr_closed
theorem c779trl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trl.values = true := by
  decide +kernel
theorem c779trr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779trr.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1904497090018) c779trl c779trr (by decide +kernel) c779trl_closed c779trr_closed
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65731230) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 10299381297
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1c034ccdf33003100c3c3033300f1
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 10299397297
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f230f80fe03c4ccd00c3c303330c32
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 10299421297
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3334fcc00c40f1f3c3ff000c3c30fcc0ccc
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf30f8f3e30c8f320fc80fe
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 10299461297
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fb00f0fc8c32f0c8c3e33f40f1f0f4ccc00c3c30f0c7cfd
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 10299469297
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80f133f4ffdffc0ccc00c3c30f3c0fcc
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cffefffb00f33fbcfe30fbc3e03f83fe
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 10299477297
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03c3f230f80fe03c4cfd00c3c303330c32
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 10299493297
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f43fd03c43cc3f303f1ffc03f03fc0cf000c3c30f3c0ccc
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033cffec03f0cf33f8c3e03f8f3230c83320fc83fe
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 10299501297
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40f10fc4cfdffc0ccc00c3c30f3c0fcc
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cffec03f0cf03f8cfe3cc83f230f83fe
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 10299509297
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3f300f133f7ff000c3c30f3c0ccc
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33c0fe3cc83f230f83fe
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 11963365297
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0fe000cc0303c43f200c000c3330c3e
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 12603365297
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03f83f10fc8c3e3330fcc00c00f003300f1
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f00f0c3f30f30ccf330ff8ffe00cc00f
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 14139381297
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d03340f1c3c400d3333ccc00c0c30f0c0031
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec0ffff230f80fe0fcb3f23337ccd30c8ff2
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 14139397297
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337ccc00c0c3033300f1
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fe00fcc3ecfc8ff2ffc80fe
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 14139413297
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033c430ccccfc33ff00f3303f30cc3c00330000c330300ccc33cf0
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cfccf3f003f80cfe300fc303e0ccf8cfcd03334c3cd00fc83f3e
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 14139461297
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d3333ccc00c0c30f0c3c31
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec0ffff230f80fe0fcb3f233f7cfdf0c8ff2
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 1) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 14139469297
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc0fec3fbff2cfc8ff230fb0fdc3c40fdf33003030c0ccc03c43f2
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 14139477297
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70f103f70fd3333ccc00c0c30f0c00f1
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff0fec0fcc3fffc8c3e0fcb3f23fc80fe
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 14139493297
noncomputable def c797tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f05e5b96c03d2f96e5b0170580796c0bc1601e5b01705e5b96c0000196cc6000038009a3c0000000060170580001803d2e0000600003b669a3c
noncomputable def c797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca06f058f2d8645c16dcb6192f05b72d8645c16000e192f0580038643d2edcb613000380796d0000f96e5b417058f2d864
noncomputable def c797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1051074943052) c797tll c797tlr
noncomputable def c797trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12f382000134bce0a978372dcad01e8000f37407a372dcdd82e03cb72b69780f2dcad00003cb6674000372d99d82e0000f2b60b8372dcad
noncomputable def c797trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa5e196e56de0b800795b7a5e001e56de0b865b95b782e0000163c07a0000ba7000b96cd23800000097960000d9a5e5807a65b3ba7
noncomputable def c797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c797trl c797trr
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57029249) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65b900f396cdb968f2d6cd200240018000), (unpackWindows 8 3 5 0x3d2e03d29784170bc16b82c0038000), c797t⟩
theorem c797tll_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tll.values = true := by
  decide +kernel
theorem c797tlr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tlr.values = true := by
  decide +kernel
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1051074943052) c797tll c797tlr (by decide +kernel) c797tll_closed c797tlr_closed
theorem c797trl_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trl.values = true := by
  decide +kernel
theorem c797trr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797trr.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 2) c797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c797trl c797trr (by decide +kernel) c797trl_closed c797trr_closed
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 2) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57029249) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 14139501297
noncomputable def c798tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef78e71b747db2000ed300038e71b5401de39c6dd00038009b440000000060336580001803db20000600f6c8003b4c
noncomputable def c798tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800048e01ec000f7940000131382000138d4e08f6c807b6d90000000ca06d9b0003dad000e01edb65f6c807b6d9
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128037223284) c798tll c798tlr
noncomputable def c798trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b0e71ee601df38f5f68ef7ce3d7da7bdf38f5f69f6c80738b6000039c6a7800380738b63db201ce2d8003ce3d7da
noncomputable def c798trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bec01cf31c07b0073cc73bec01cf31ed9b000058f7bec39c7b9807680039eeb65a000e7b807b0000ca7
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029465120486) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39062) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731ce200240018000), (unpackWindows 11 3 5 0xfb64f6cdb367bec77d807b3def3bde03bc0038000), c798t⟩
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tll.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tlr.values = true := by
  decide +kernel
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128037223284) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trl.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trr.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029465120486) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39062) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 14139509297
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc0fec3fbff2cfc8ff230fb0fdc3c40fdf33003030c0ccc03c43f2
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 15419381297
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700df33003100c3c303330c31
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc3e03fb0fecfc8ff230cbc320fcbff2
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 15419397297
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13337ccc00c3c303330c31
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0fec3fbff20fcb3f23fc8c3e
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 15419421297
noncomputable def c802tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16718c6340059d2348b03ae748d22c00038009b3c3ae601d22c0059c6348b0000000006032538000180016601d22c0eb9c6348b0
noncomputable def c802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb64a000e874f6c8074615000118d185400052346150000000ca04000468c28101663a46340059c6918d03db20000a040005194281
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24111159504) c802tll c802tlr
noncomputable def c802trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb64a0000e08075c691a4d000f466976407b0e8cd65000a3a469340758e91a4d000f48d18b4002c631a4d000b48c6934002c691a4d
noncomputable def c802trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b0000ca7000b1a327480758e8c9ea01d71a327a8002d2349b2000a00012380000009796000b18d26c80028e8c9d2
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1241986) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73976349) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa46918d003a46911d2348c6318c68c1d1800240018000), (unpackWindows 7 3 5 0x7b6407b00eb000f6c940028000), c802t⟩
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tll.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tlr.values = true := by
  decide +kernel
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24111159504) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trl.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trr.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1241986) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73976349) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 15419437297
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f330fcc00c3c303333fcc
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23f37c320fc8ccd3fc7ff13037ccd
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe33fbcfe0ff80feffc8c3ef0fb0fe
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33ffff803fc0ff33f
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 15419461297
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3df330c3100c3c303333c31
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 15419469297
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23ff7c3233f70f130f7cfd30c4fccff30ccc00c3c30f3300f1
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3ff83fecffbffe33f80fec3f8c3e3fcbff2f0fbcfe
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 15419477297
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdf330c3100c3c303333c31
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03fb0fec0ffff20fcb3f23fc8c3e
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 15419493297
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4c3d30c4fccff300f10f30cccf3300cc00c3c30c3333cc
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f03fb0fec0fcff2ffc83f2f3f7c32cfc8c3e
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 15419501297
noncomputable def c808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff30c3103c7ccc00c3c303330fcc
noncomputable def c808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f4c3dcfc4ff1ffc40fd
noncomputable def c808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c808tll c808tlr
noncomputable def c808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3fcbff230f83f23ff7ffdf0cb3f2
noncomputable def c808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c808trl c808trr
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c808t⟩
theorem c808tll_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tll.values = true := by
  decide +kernel
theorem c808tlr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tlr.values = true := by
  decide +kernel
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c808tll c808tlr (by decide +kernel) c808tll_closed c808tlr_closed
theorem c808trl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trl.values = true := by
  decide +kernel
theorem c808trr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trr.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c808trl c808trr (by decide +kernel) c808trl_closed c808trr_closed
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 15419509297
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7c3233f70f130f7cfd30c4fccff30ccc00c3c30f3300f1
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfffffecff8ffec0fc0fec3fbff2cfc8ff230f83fe
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 15419517297
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcb0f133f7cfdf330c3100c3c3033300f1
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff03fb0fe3fcbff230fb03f
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 16699381297
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1c037ccc00c3c303330031
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f80fec3f8ff230c83f2cfcbff2
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 16699397297
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337ccc00c3c3033300f1
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0fec3fbff20fcb3f23fc8c3e
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
