import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c730M : Machine 4 := unpackMachine4 2595421597
noncomputable def c730tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd23a31ec0058318c7b02cd34631ec0058518c7b09e600000600b34800038c000000006000548000180ccd20000600b34b18c7b0
noncomputable def c730tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x160f7d1ec0b34b1f47b00160c7d1ec0b34bdf47b0016001d1ec0b348df47b02cd2fa31ec00583e8c7b02cd201d1ec00580df47b0
noncomputable def c730tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23637575600) c730tlll c730tllr
noncomputable def c730tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd347bdf40b348def7d02cd2c7bdf40b34bdef7d02cd201bdf40b34b18f7d0016147d1ec0b3480037d00160000df40b34d18f7d0
noncomputable def c730tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000e8940003e8c615000001d1854b3b000051d00014630a040000e8c2812cd2fa3df4000000032810000c630a04000318c615
noncomputable def c730tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770022373328) c730tlrl c730tlrr
noncomputable def c730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770093041584) c730tll c730tlr
noncomputable def c730trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cf2000e704059d1efa2501663a3e894059be8fa25016637be894059b1efa25016601be894059b18fa250167463e894059bdefa25
noncomputable def c730trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb47d19340028df464d000ac7d1934002bdf464d000afa3e704002d18c64d000ac63e704002d18f9c1000a3a3e704b3c807464d
noncomputable def c730trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671545793) c730trll c730trlr
noncomputable def c730trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x166000d2f80028e8c832000afa320c800280748322cf200020a8002b18c83201663a31994002800048e9e660001238002d18c832
noncomputable def c730trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598007b270166c7d12f8059bdf44be016747d12f805980744be016746312f80598e8c4be0166fa312f80598df44be
noncomputable def c730trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24076928190) c730trrl c730trrr
noncomputable def c730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24025017561) c730trl c730trr
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721264450085) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xa3e8f7d18fa0df400e8fa3c747d1ef7bdec7bc6f7d18f631e01bdf460e8ca318c6300018000), (unpackWindows 5 3 5 0x16799e6602cc0028000), c730t⟩
theorem c730tlll_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlll.values = true := by
  decide +kernel
theorem c730tllr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tllr.values = true := by
  decide +kernel
theorem c730tll_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23637575600) c730tlll c730tllr (by decide +kernel) c730tlll_closed c730tllr_closed
theorem c730tlrl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlrl.values = true := by
  decide +kernel
theorem c730tlrr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlrr.values = true := by
  decide +kernel
theorem c730tlr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770022373328) c730tlrl c730tlrr (by decide +kernel) c730tlrl_closed c730tlrr_closed
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770093041584) c730tll c730tlr (by decide +kernel) c730tll_closed c730tlr_closed
theorem c730trll_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trll.values = true := by
  decide +kernel
theorem c730trlr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trlr.values = true := by
  decide +kernel
theorem c730trl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671545793) c730trll c730trlr (by decide +kernel) c730trll_closed c730trlr_closed
theorem c730trrl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trrl.values = true := by
  decide +kernel
theorem c730trrr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trrr.values = true := by
  decide +kernel
theorem c730trr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24076928190) c730trrl c730trrr (by decide +kernel) c730trrl_closed c730trrr_closed
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24025017561) c730trl c730trr (by decide +kernel) c730trl_closed c730trr_closed
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721264450085) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 7715421597
noncomputable def c731tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff03ffc0fcf030fc0f3f0303c0f0f0000c0f03000cc0ccf0
noncomputable def c731tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c7f3fcffff00c31ffcf3f0fc0ccf3f33c0fcf3fcfc
noncomputable def c731tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c731tll c731tlr
noncomputable def c731trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f83fcd0cc083f0203c3430cd0cfc43ff100c3433cd
noncomputable def c731trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c0ccf3f33cf3cf3cff8fffe0fcf8f0fe3f3f8f0cf
noncomputable def c731tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c731trl c731trr
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c731t⟩
theorem c731tll_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tll.values = true := by
  decide +kernel
theorem c731tlr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tlr.values = true := by
  decide +kernel
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c731tll c731tlr (by decide +kernel) c731tll_closed c731tlr_closed
theorem c731trl_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trl.values = true := by
  decide +kernel
theorem c731trr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731trr.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 2) c731tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c731trl c731trr (by decide +kernel) c731trl_closed c731trr_closed
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 8995421597
noncomputable def c732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3c4ff1ffc40f1f3f3ffc00c4cf1
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c732tll c732tlr
noncomputable def c732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08fcdff34c02fc34ccdf03430d3c37ccd
noncomputable def c732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fcfef0f8f3efcfbffe
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c732t⟩
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tll.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tlr.values = true := by
  decide +kernel
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trl.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732trr.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 10275421597
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc400f10cfc7fffcfc3f3f3fc030c4fff03cfc0cff03c3c000303c0c0c0f030fc3f03c
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3c33cf3cf3cff83f3e3c3f8fffe0c0f833020fc0833cd03c3430cd0ff34333e
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 14115421597
noncomputable def c734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3c4ff1ffc40f1f3f3ffc00c4cf1
noncomputable def c734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c734tll c734tlr
noncomputable def c734trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08fcdff34c02fc34ccdf03430d3c37ccd
noncomputable def c734trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfef0f8f3efcfbffe
noncomputable def c734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c734trl c734trr
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c734t⟩
theorem c734tll_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tll.values = true := by
  decide +kernel
theorem c734tlr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tlr.values = true := by
  decide +kernel
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c734tll c734tlr (by decide +kernel) c734tll_closed c734tlr_closed
theorem c734trl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734trl.values = true := by
  decide +kernel
theorem c734trr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734trr.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c734trl c734trr (by decide +kernel) c734trl_closed c734trr_closed
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 15395421597
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3c4ff1ffc40f1f3f3ffc00c4cf1
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08fcdff34c02fc34ccdf03430d3c37ccd
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfef0f8f3efcfbffe
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 16675421597
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3cf0cfc3ff0ccc3f3000c3030f0c30f0
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdf3c4ff1ffc40f1f3f3ffc00c4cf1
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08fcdff34c02fc34ccdf03430d3c37ccd
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffcfef0f8f3efcfbffe
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 21795421597
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f10ffc40c31fcff3fffc003c4cff0fc0f0c0f0000c0f03030fc3f0fc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcfffe3c3f8f3fe3c3fc33020fc0833cd03c3430cd0ff34303e
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 35581217
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c7fc31003c4c0f10f0c73c31000c0f030030c4fc31
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303e3cc0bf3020c0fb30cd30c37c30d0c3343302
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 35741217
noncomputable def c739tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c313f0c4cc31f30c43c313c0c00c31000c03030cc0c30c31
noncomputable def c739tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f100c34f331fccc400f1f0cc4333100cc7033130cc73331
noncomputable def c739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c739tll c739tlr
noncomputable def c739trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333023cc0830cdcc3343302c0334c0cd30c37c30d00337c0cd
noncomputable def c739trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fb003e300fbc03ecc308f0c23030bc0c20c30bf0c2
noncomputable def c739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c739trl c739trr
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c739t⟩
theorem c739tll_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tll.values = true := by
  decide +kernel
theorem c739tlr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tlr.values = true := by
  decide +kernel
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c739tll c739tlr (by decide +kernel) c739tll_closed c739tlr_closed
theorem c739trl_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trl.values = true := by
  decide +kernel
theorem c739trr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739trr.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 2) c739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c739trl c739trr (by decide +kernel) c739trl_closed c739trr_closed
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 99901237
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1f0c703130c40f1ff303cccf330ccfc300ccf330031
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c740tll c740tlr
noncomputable def c740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdfc3730d3c34ccdf03700d3037ff1cfc4ff1003430d
noncomputable def c740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3cc0f0c3fffbcfe3ffb003fcfbc3e3cfbf02f008f0230f8cfe
noncomputable def c740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c740trl c740trr
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740trl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trl.values = true := by
  decide +kernel
theorem c740trr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740trr.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c740trl c740trr (by decide +kernel) c740trl_closed c740trr_closed
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 99901257
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c400f1c03c4fc310f0c73c31ff0c4cc31030c70c31c00300030c00c0f030000c7cc31
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030cc0033030c303e3cc0bf302cc0f83302cc3343002f0c34030dc0c34c30d0c3373302
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 99901277
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c4030dff0c73c313f0c400f1f30c70c31330c7000c000c0f030030c43c31
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030c303e3cc0bf3020000c00020cc0830cd30c37c30dcc3373302
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 99901297
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c4fc310f0c73c31ff0c70c31330c7000c000c0f030030c7cc31
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030c303e3cc0bf3020000f30cd0cc0bc30dc0c34c30d0c3373302
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 99901357
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c7c0f1ff0c73c313f0c400f1030c4c031f00c4f030000c30030c00303c31
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030f303efcc08303e3000f30020cc0830cd30c37c30dcc334f302
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 99901377
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333ccc0c3000cf033f0c0fc00f0f3c033000c3c30fcc3ff0
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03430dc0373f10034c0dc3c7c3103c7031ff3003130c43f1
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0bf020c08c02f00b3020008fcdff34ccd3c37f0df337002
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c30c0f303c30cffe000ff3ef0f8f3e33fb003
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 99901397
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f100c3400f13f0c7fc31303c40c310f0c4f030000c30030c00333c31
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3030fc0c3cc0f8c003f000cf302fcc0b30cdf0c3430cd0cc08303e
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 99901457
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c400f1c03c4fc310f0c73c31ff0c4cc31030c70c31c00f00030c00c0f0300c0c7cc31
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030fc0033030c303e3cc0bf302cc0f83302cc334f002f0c34030dc0c34c30d0c3373302
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 99901477
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03c700f1303c7fc31cf0c4fc31003c7cc31c30c4cc31c00f00030c00c0f030030c43c31
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c33000cc0c30c0f8f302fcc0b303e0cc0b30cd0c00bc30dc0c34c30d0c3373302
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 99901497
noncomputable def c749tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040000f0e281bca801e1312f2a0f0e8b096d601e22e372a00038e0a26800012313b5800018096d60001232893000018000000000601693000018001560000600b2a000048c
noncomputable def c749tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f2de1ccc2ddcb787330b689d8003c2d000a000f0b569d8003c2d2cb787330b689a0f0e6252ca83c398965448003d99dad2000f6653448003d9996d63c39896f2a0f0e625
noncomputable def c749tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 493333) c749tlll c749tllr
noncomputable def c749tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbcb6cc3af2772db30ebc9a276cc3af265bbb30ebc95a76cc3af24b2db30ebc9ddeecc3af24b7bb30ebc9bdeecc3af24002b30ebc9bcb63c470b772d8f11c2d016ecc3af253bbb30ebc9
noncomputable def c749tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1344e1ccdd195138733746f2dc70ebc9a2771c3af24b2dc70ebc9dcb71c3af253bbc70ebc996ef1c3af26f7bc70ebc9016f1c3af24b7bc70ebc9ddef1c3af2569dc70ebc9
noncomputable def c749tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745597897) c749tlrl c749tlrr
noncomputable def c749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 768143858733) c749tll c749tlr
noncomputable def c749trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2de4e661db6f79399876d951201e1db76b4807876d4d1201e1db4059399876dbde587477465b90071dd12de5874774777961ccdd12de58733746f7961ccdd14ee401c774777961d1dd1
noncomputable def c749trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x289d8f0e9322cb63c3a4c969d800058e96e588e1db4002800058ea276000163af79623876ddde588e1db4059623876d4ee4e661db65b9399876d2de588e1db53b9623876d
noncomputable def c749trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3812112303981) c749trll c749trlr
noncomputable def c749trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x96ef88e24eb72d80035c6ddef88e24e8b7be23893abdef88e24e93bbe23893a96eee6624eb77bb99893a4eeee6624e8b7bb99893a000a01e24e805bb99893abdeee6624e805be23893a
noncomputable def c749trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f790f11a63dde43c4698f77961cca632de5873298ef7961cca632de43c4698e5b90078a3b9512000e98e5448000303dad20000c0d34480003034ee401e28ec0590003a63
noncomputable def c749trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3242045007302) c749trrl c749trrr
noncomputable def c749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3242045008178) c749trl c749trr
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23993306577) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc470e66003c0f111e1d87300018000), (unpackWindows 26 3 5 0x372dde5b2cb744ed69dcb774eefbbdef7b96f7016f7950b2a513496e49dcb7795ef22de402ca5b5ca894d13b5a40028000), c749t⟩
theorem c749tlll_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tlll.values = true := by
  decide +kernel
theorem c749tllr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tllr.values = true := by
  decide +kernel
theorem c749tll_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 493333) c749tlll c749tllr (by decide +kernel) c749tlll_closed c749tllr_closed
theorem c749tlrl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tlrl.values = true := by
  decide +kernel
theorem c749tlrr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tlrr.values = true := by
  decide +kernel
theorem c749tlr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745597897) c749tlrl c749tlrr (by decide +kernel) c749tlrl_closed c749tlrr_closed
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 768143858733) c749tll c749tlr (by decide +kernel) c749tll_closed c749tlr_closed
theorem c749trll_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trll.values = true := by
  decide +kernel
theorem c749trlr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trlr.values = true := by
  decide +kernel
theorem c749trl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3812112303981) c749trll c749trlr (by decide +kernel) c749trll_closed c749trlr_closed
theorem c749trrl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trrl.values = true := by
  decide +kernel
theorem c749trrr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trrr.values = true := by
  decide +kernel
theorem c749trr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3242045007302) c749trrl c749trrr (by decide +kernel) c749trrl_closed c749trrr_closed
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3242045008178) c749trl c749trr (by decide +kernel) c749trl_closed c749trr_closed
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23993306577) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 99901537
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff0fffc0cff0f3fc03ff3003cfc0f0c0f0000c0f03003fc0f0fc
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe3030c303e3c3f833fe00c3430cd003c433f103fc43302
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 4 3 2 0x3c3300), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 99901557
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3f3cffc003cf0f00f0f3c033000c3c30fcc03f0
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7c3103c70f100c7031f3f03fcfff0c31
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c751tll c751tlr
noncomputable def c751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37f0d3337ccd0c3730dc034c0df034f0d
noncomputable def c751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0cffec00f30330f8f3ef008f02fc08cfe
noncomputable def c751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c751trl c751trr
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751trl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trl.values = true := by
  decide +kernel
theorem c751trr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trr.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c751trl c751trr (by decide +kernel) c751trl_closed c751trr_closed
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 99901597
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030c30cd0cc08303e030c400f1000c0f030c00f0030d
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 163901217
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003400f1c03c4fc310f0c73c31ff0c4cc31030c70c31300c400303c0c30031f00c7cc31
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c33000cc0c3fcc0b33023cc08303ecc00b30cd0c00bc30dc0c34c30d0c3343302
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 1507901217
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c4cc31f30c43c313c0c00c31000c300300c0c30c31
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f1003c700f1303c4c331ff0c40331c0cc7c331
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333020c33730cd0cc0800cdc0c34c30df0c3700cd
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fcc0f8c0c3f030f003efcc0830c2cc308303e
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 2787901217
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c4cc31f30c43c31c00c40c31000c030303c0c30c31
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3700f100c37030d30cc7c331ff0c40331c0cc400f1
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0830020cc0b3302cc33400020033700cd0c3370002
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f3000cc0c3f030c303e0c30b30c2c00f80003
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 4067901217
noncomputable def c756tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c31330c7cc310f0c40c31000c030303c0c30c31
noncomputable def c756tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030d003c700f100c34c331ff0c40331c0cc7c331
noncomputable def c756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c756tll c756tlr
noncomputable def c756trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333020000b00020cc0830cdf0c3400cdc033730cd
noncomputable def c756trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0000cc0c3f030f003efcc0830c2cc308303e
noncomputable def c756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c756trl c756trr
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c756t⟩
theorem c756tll_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tll.values = true := by
  decide +kernel
theorem c756tlr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tlr.values = true := by
  decide +kernel
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c756tll c756tlr (by decide +kernel) c756tll_closed c756tlr_closed
theorem c756trl_closed : every (GhostNGram.checkLocal c756M c756S 2) c756trl.values = true := by
  decide +kernel
theorem c756trr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756trr.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 2) c756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c756trl c756trr (by decide +kernel) c756trl_closed c756trr_closed
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 2) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 5347901217
noncomputable def c757tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c31330c7cc310f0c40c31000c030303c0c30c31
noncomputable def c757tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030d003c700f100c34c331ff0c40331c0cc7c331
noncomputable def c757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c757tll c757tlr
noncomputable def c757trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf302000083302ccc0830cdf0c3400cdc033730cd
noncomputable def c757trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00fc000cc0c3f030c303e0c30b30c2c00f80003
noncomputable def c757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c757trl c757trr
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c757t⟩
theorem c757tll_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tll.values = true := by
  decide +kernel
theorem c757tlr_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tlr.values = true := by
  decide +kernel
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c757tll c757tlr (by decide +kernel) c757tll_closed c757tlr_closed
theorem c757trl_closed : every (GhostNGram.checkLocal c757M c757S 2) c757trl.values = true := by
  decide +kernel
theorem c757trr_closed : every (GhostNGram.checkLocal c757M c757S 2) c757trr.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 2) c757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c757trl c757trr (by decide +kernel) c757trl_closed c757trr_closed
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 2) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 7907901217
noncomputable def c758tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30fc0c00c30c30c33030000c300300c0c0f030
noncomputable def c758tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300310c3c03cf0000c733303f0c3fc300ccc0f330
noncomputable def c758tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212016) c758tllll c758tlllr
noncomputable def c758tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc31030c70c31330c4f031f00c43031cc0c7f031
noncomputable def c758tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333130cc7c3310ccc40331cf0c4fc31ff0c70331
noncomputable def c758tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c758tllrl c758tllrr
noncomputable def c758tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c758tlll c758tllr
noncomputable def c758tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f1003c700f1303c4cf31fccc40f31c3cc7cf31
noncomputable def c758tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c0d3c037f00d03034300dc0034c00df0037300d
noncomputable def c758tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c758tlrll c758tlrlr
noncomputable def c758tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30d00c37030d30c34fc0df30343c0dcf037fc0d
noncomputable def c758tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334c0cdf033400cdccc34f30dfcc3700cd
noncomputable def c758tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c758tlrrl c758tlrrr
noncomputable def c758tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c758tlrl c758tlrr
noncomputable def c758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c758tll c758tlr
noncomputable def c758trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdf33343ccdcf3370ccd3c337f0cd03334cccd
noncomputable def c758trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c02fc0080c02c300b30020000b00020c008f002
noncomputable def c758trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c758trlll c758trllr
noncomputable def c758trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc2ccc08f302fcc0b03023f00bfc0200c083302
noncomputable def c758trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc2c33083cc2cf30bf0c20c30b30c23c3080cc2
noncomputable def c758trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c758trlrl c758trlrr
noncomputable def c758trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c758trll c758trlr
noncomputable def c758trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ecc0f80c3ec30fb003e0cf0b33c2000f8303e
noncomputable def c758trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3030300ccc03f300cc00300cfb033e0000fc003
noncomputable def c758trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212030) c758trrll c758trrlr
noncomputable def c758trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f3330fccc30003fc0c3f0c0c00c33030c0cc3
noncomputable def c758trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333fc30f3033c030f0303ccc0ff303cc30f
noncomputable def c758trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245775) c758trrrl c758trrrr
noncomputable def c758trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c758trrl c758trrr
noncomputable def c758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261314) c758trl c758trr
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c758t⟩
theorem c758tllll_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tllll.values = true := by
  decide +kernel
theorem c758tlllr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tlllr.values = true := by
  decide +kernel
theorem c758tlll_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212016) c758tllll c758tlllr (by decide +kernel) c758tllll_closed c758tlllr_closed
theorem c758tllrl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tllrl.values = true := by
  decide +kernel
theorem c758tllrr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tllrr.values = true := by
  decide +kernel
theorem c758tllr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c758tllrl c758tllrr (by decide +kernel) c758tllrl_closed c758tllrr_closed
theorem c758tll_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c758tlll c758tllr (by decide +kernel) c758tlll_closed c758tllr_closed
theorem c758tlrll_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tlrll.values = true := by
  decide +kernel
theorem c758tlrlr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tlrlr.values = true := by
  decide +kernel
theorem c758tlrl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c758tlrll c758tlrlr (by decide +kernel) c758tlrll_closed c758tlrlr_closed
theorem c758tlrrl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tlrrl.values = true := by
  decide +kernel
theorem c758tlrrr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tlrrr.values = true := by
  decide +kernel
theorem c758tlrr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c758tlrrl c758tlrrr (by decide +kernel) c758tlrrl_closed c758tlrrr_closed
theorem c758tlr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c758tlrl c758tlrr (by decide +kernel) c758tlrl_closed c758tlrr_closed
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c758tll c758tlr (by decide +kernel) c758tll_closed c758tlr_closed
theorem c758trlll_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trlll.values = true := by
  decide +kernel
theorem c758trllr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trllr.values = true := by
  decide +kernel
theorem c758trll_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c758trlll c758trllr (by decide +kernel) c758trlll_closed c758trllr_closed
theorem c758trlrl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trlrl.values = true := by
  decide +kernel
theorem c758trlrr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trlrr.values = true := by
  decide +kernel
theorem c758trlr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c758trlrl c758trlrr (by decide +kernel) c758trlrl_closed c758trlrr_closed
theorem c758trl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c758trll c758trlr (by decide +kernel) c758trll_closed c758trlr_closed
theorem c758trrll_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trrll.values = true := by
  decide +kernel
theorem c758trrlr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trrlr.values = true := by
  decide +kernel
theorem c758trrl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212030) c758trrll c758trrlr (by decide +kernel) c758trrll_closed c758trrlr_closed
theorem c758trrrl_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trrrl.values = true := by
  decide +kernel
theorem c758trrrr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trrrr.values = true := by
  decide +kernel
theorem c758trrr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245775) c758trrrl c758trrrr (by decide +kernel) c758trrrl_closed c758trrrr_closed
theorem c758trr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c758trrl c758trrr (by decide +kernel) c758trrl_closed c758trrr_closed
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 2) c758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261314) c758trl c758trr (by decide +kernel) c758trl_closed c758trr_closed
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 2) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 9187901217
noncomputable def c759tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c70c31330c7cc310c0c73031000c030303c0c00c31
noncomputable def c759tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c3400f1c03c4030dc0cc4c3313f0c7fc3100cc7c331
noncomputable def c759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c759tll c759tlr
noncomputable def c759trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0b00023c00833020c33730cdf0c3400cdc03340002
noncomputable def c759trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003fc0033030fc0c3c00f8303efcc0830c2cc3080003
noncomputable def c759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c759trl c759trr
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c759t⟩
theorem c759tll_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tll.values = true := by
  decide +kernel
theorem c759tlr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tlr.values = true := by
  decide +kernel
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c759tll c759tlr (by decide +kernel) c759tll_closed c759tlr_closed
theorem c759trl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759trl.values = true := by
  decide +kernel
theorem c759trr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759trr.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c759trl c759trr (by decide +kernel) c759trl_closed c759trr_closed
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 10467901217
noncomputable def c760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c7cc310f0c73c31030c70c31000c030303c0c0cc31
noncomputable def c760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c34030dc0c34c30df0cc400f100cc7033130cc700f1
noncomputable def c760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261169) c760tll c760tlr
noncomputable def c760trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0b30020cc0b33020000b0002c033430cdcc3343002
noncomputable def c760trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f3000cc0c3f030c303e0c30b30c2c00f80003
noncomputable def c760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c760trl c760trr
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c760t⟩
theorem c760tll_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tll.values = true := by
  decide +kernel
theorem c760tlr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlr.values = true := by
  decide +kernel
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261169) c760tll c760tlr (by decide +kernel) c760tll_closed c760tlr_closed
theorem c760trl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trl.values = true := by
  decide +kernel
theorem c760trr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trr.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c760trl c760trr (by decide +kernel) c760trl_closed c760trr_closed
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 2) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
