import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2808M : Machine 4 := unpackMachine4 14619847237
noncomputable def c2808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc333f0c033030cc033c0ccc333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c2808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32c0c8c32ffc73f13fc4032f3c70f133c7fcc0f333cc03c43f1
noncomputable def c2808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2808tll c2808tlr
noncomputable def c2808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ecc38f0ef03b00e303830effcb3f23fcbf32ccc8f320fc800e
noncomputable def c2808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfffff0fcc33f0ccfffc0fc033c0ffcecf38fce300ccc3
noncomputable def c2808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2808trl c2808trr
noncomputable def c2808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2808tl c2808tr
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2808t⟩
theorem c2808tll_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tll.values = true := by
  decide +kernel
theorem c2808tlr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tlr.values = true := by
  decide +kernel
theorem c2808tl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2808tll c2808tlr (by decide +kernel) c2808tll_closed c2808tlr_closed
theorem c2808trl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808trl.values = true := by
  decide +kernel
theorem c2808trr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808trr.values = true := by
  decide +kernel
theorem c2808tr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2808trl c2808trr (by decide +kernel) c2808trl_closed c2808trr_closed
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2808tl c2808tr (by decide +kernel) c2808tl_closed c2808tr_closed
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 14875847237
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc30ff0cf3803f203c383fce3ffc4f0f13cfc4f00c000c3c030003c40c32
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 14939847237
noncomputable def c2810tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3a8e3820000bb38e0807680035a19c5a000d684000006538201da0001032716800040c00000000600ed400001808b5000006000000003281
noncomputable def c2810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x798d767469c6635d9d1a719d1d474601e76751d1a719d9d47463ce201aecda338806bb3600016751c780000d7671e000e01aecd8079d1d4746
noncomputable def c2810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85804830) c2810tll c2810tlr
noncomputable def c2810trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79806b8da9c6601ae36a719ba8e8d201e6bb3a34a719aece8d23ce2bb3a93a338aecea4e3ce2ea3a93a338ba8ea4e000ebb3a938079ba8e8d2
noncomputable def c2810trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf388d769bb8ce235da6ecf38d9d49bb8ce367526ec0038d769bb3ce347526ee338d1d49bb3ce2000dabe33880036af000f47526ec003d9d49bb
noncomputable def c2810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538071) c2810trl c2810trr
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000925774) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1aed67528ea2ece751c01ac0018000), (unpackWindows 8 3 5 0x9c6603ce3389e719c5a03b40038000), c2810t⟩
theorem c2810tll_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tll.values = true := by
  decide +kernel
theorem c2810tlr_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tlr.values = true := by
  decide +kernel
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85804830) c2810tll c2810tlr (by decide +kernel) c2810tll_closed c2810tlr_closed
theorem c2810trl_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810trl.values = true := by
  decide +kernel
theorem c2810trr_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810trr.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538071) c2810trl c2810trr (by decide +kernel) c2810trl_closed c2810trr_closed
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000925774) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 15003847237
noncomputable def c2811tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cc3cc3003cc00c30000c30030f00c30c30
noncomputable def c2811tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0033cff0000300ff000fc303f0f0fc30ff0
noncomputable def c2811tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249648) c2811tllll c2811tlllr
noncomputable def c2811tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30fc0cff0330c0c3c033f00c03033cc0c
noncomputable def c2811tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc333c0cc3c33000ccf3c30ff0cffc3300cc
noncomputable def c2811tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c2811tllrl c2811tllrr
noncomputable def c2811tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245772) c2811tlll c2811tllr
noncomputable def c2811tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3303ccf0f33fcccc3333cccc3f33003cc
noncomputable def c2811tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c400f1c03c4ffcc03f330fccf3f33ffcc
noncomputable def c2811tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2811tlrll c2811tlrlr
noncomputable def c2811tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc7fcf103fc7ccf1fc3c40cf1c33c4fcf1
noncomputable def c2811tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c8f032fc0cb00323ffc7fff1000cbc032
noncomputable def c2811tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2811tlrrl c2811tlrrr
noncomputable def c2811tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2811tlrl c2811tlrr
noncomputable def c2811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c2811tll c2811tlr
noncomputable def c2811trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcbc3f23cfc803f2f30c8fc32ff0cb03f2
noncomputable def c2811trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03b000ef003bfff2c3fcbcff23ffc8000e
noncomputable def c2811trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2811trlll c2811trllr
noncomputable def c2811trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0383c0ecf03b0c0e3c03bf00e0303bcc0e
noncomputable def c2811trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38ff0effc383f0e03c3b0f0ef3c3b3f0e
noncomputable def c2811trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c2811trlrl c2811trlrr
noncomputable def c2811trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2811trll c2811trlr
noncomputable def c2811trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cfffce0c0cf3fce3cf3bf3ce0ff38ffce
noncomputable def c2811trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccc3f33cfcccfc33fc0cc3c33cf0cffc33
noncomputable def c2811trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2811trrll c2811trrlr
noncomputable def c2811trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fffcffff33ffff3fc33fffcffc3cffcc3fff0fffffccf3f3fcfccfff30c3ff3cff
noncomputable def c2811trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c2811trrl c2811trrr
noncomputable def c2811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2811trl c2811trr
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199730) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 7 3 2 0x3f3f30fcc00), c2811t⟩
theorem c2811tllll_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tllll.values = true := by
  decide +kernel
theorem c2811tlllr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tlllr.values = true := by
  decide +kernel
theorem c2811tlll_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249648) c2811tllll c2811tlllr (by decide +kernel) c2811tllll_closed c2811tlllr_closed
theorem c2811tllrl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tllrl.values = true := by
  decide +kernel
theorem c2811tllrr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tllrr.values = true := by
  decide +kernel
theorem c2811tllr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c2811tllrl c2811tllrr (by decide +kernel) c2811tllrl_closed c2811tllrr_closed
theorem c2811tll_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245772) c2811tlll c2811tllr (by decide +kernel) c2811tlll_closed c2811tllr_closed
theorem c2811tlrll_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tlrll.values = true := by
  decide +kernel
theorem c2811tlrlr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tlrlr.values = true := by
  decide +kernel
theorem c2811tlrl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2811tlrll c2811tlrlr (by decide +kernel) c2811tlrll_closed c2811tlrlr_closed
theorem c2811tlrrl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tlrrl.values = true := by
  decide +kernel
theorem c2811tlrrr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tlrrr.values = true := by
  decide +kernel
theorem c2811tlrr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2811tlrrl c2811tlrrr (by decide +kernel) c2811tlrrl_closed c2811tlrrr_closed
theorem c2811tlr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2811tlrl c2811tlrr (by decide +kernel) c2811tlrl_closed c2811tlrr_closed
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c2811tll c2811tlr (by decide +kernel) c2811tll_closed c2811tlr_closed
theorem c2811trlll_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trlll.values = true := by
  decide +kernel
theorem c2811trllr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trllr.values = true := by
  decide +kernel
theorem c2811trll_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2811trlll c2811trllr (by decide +kernel) c2811trlll_closed c2811trllr_closed
theorem c2811trlrl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trlrl.values = true := by
  decide +kernel
theorem c2811trlrr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trlrr.values = true := by
  decide +kernel
theorem c2811trlr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c2811trlrl c2811trlrr (by decide +kernel) c2811trlrl_closed c2811trlrr_closed
theorem c2811trl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2811trll c2811trlr (by decide +kernel) c2811trll_closed c2811trlr_closed
theorem c2811trrll_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trrll.values = true := by
  decide +kernel
theorem c2811trrlr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trrlr.values = true := by
  decide +kernel
theorem c2811trrl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2811trrll c2811trrlr (by decide +kernel) c2811trrll_closed c2811trrlr_closed
theorem c2811trrr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trrr.values = true := by
  decide +kernel
theorem c2811trr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c2811trrl c2811trrr (by decide +kernel) c2811trrl_closed c2811trrr_closed
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2811trl c2811trr (by decide +kernel) c2811trl_closed c2811trr_closed
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199730) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 15131847237
noncomputable def c2812tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc333f0c033030cc033c0ccc333f0c3c03f0ccc0030c0c033003c000c
noncomputable def c2812tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8032c0c8ff10fc73f1ffc4cf103c70f13f33ccc0f333ccff33cf1
noncomputable def c2812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2812tll c2812tlr
noncomputable def c2812trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3b30e3c3bc0ec038c0e0c3bff2cfc8ff2fcc8332ccc8f320fc800e
noncomputable def c2812trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfffffcfcf33fcccfffccfc333ccffcecf38fce30cccf3
noncomputable def c2812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2812trl c2812trr
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2812t⟩
theorem c2812tll_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tll.values = true := by
  decide +kernel
theorem c2812tlr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tlr.values = true := by
  decide +kernel
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2812tll c2812tlr (by decide +kernel) c2812tll_closed c2812tlr_closed
theorem c2812trl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812trl.values = true := by
  decide +kernel
theorem c2812trr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812trr.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2812trl c2812trr (by decide +kernel) c2812trl_closed c2812trr_closed
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 15259847237
noncomputable def c2813tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30f00fc333000c30300cc00f0
noncomputable def c2813tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3300ccc33330cc033c0c0c33f0c
noncomputable def c2813tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c2813tlll c2813tllr
noncomputable def c2813tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccbc320ccb032ffc403230cb3f1f3c43f1c3c73ccff300f133c4ff1
noncomputable def c2813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2813tll c2813tlr
noncomputable def c2813trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33380cec338f0e0c3b30efc38c0e003b00e3fcbf320fcb3f2ffcbc0e
noncomputable def c2813trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffff3f3ccff333fff33f0ccf33ff383cecf38fce30cccf3
noncomputable def c2813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2813trl c2813trr
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2813t⟩
theorem c2813tlll_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tlll.values = true := by
  decide +kernel
theorem c2813tllr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tllr.values = true := by
  decide +kernel
theorem c2813tll_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c2813tlll c2813tllr (by decide +kernel) c2813tlll_closed c2813tllr_closed
theorem c2813tlr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tlr.values = true := by
  decide +kernel
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2813tll c2813tlr (by decide +kernel) c2813tll_closed c2813tlr_closed
theorem c2813trl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813trl.values = true := by
  decide +kernel
theorem c2813trr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813trr.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2813trl c2813trr (by decide +kernel) c2813trl_closed c2813trr_closed
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 15323847237
noncomputable def c2814tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c2814tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc333f0c033330c3033c0c0c30f0c
noncomputable def c2814tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2814tlll c2814tllr
noncomputable def c2814tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4fccf3303cccf33fcc
noncomputable def c2814tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb03230cbff10fc73f13fc4032
noncomputable def c2814tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2814tlrl c2814tlrr
noncomputable def c2814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2814tll c2814tlr
noncomputable def c2814trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f2ccc8f32fccb3f2
noncomputable def c2814trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3bf0e0f3b30e303bc0e0c38f0e
noncomputable def c2814trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2814trll c2814trlr
noncomputable def c2814trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3ccf33ff38c33f0cff33
noncomputable def c2814trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2814trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2814trrl c2814trrr
noncomputable def c2814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2814trl c2814trr
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2814t⟩
theorem c2814tlll_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tlll.values = true := by
  decide +kernel
theorem c2814tllr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tllr.values = true := by
  decide +kernel
theorem c2814tll_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2814tlll c2814tllr (by decide +kernel) c2814tlll_closed c2814tllr_closed
theorem c2814tlrl_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tlrl.values = true := by
  decide +kernel
theorem c2814tlrr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tlrr.values = true := by
  decide +kernel
theorem c2814tlr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2814tlrl c2814tlrr (by decide +kernel) c2814tlrl_closed c2814tlrr_closed
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2814tll c2814tlr (by decide +kernel) c2814tll_closed c2814tlr_closed
theorem c2814trll_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814trll.values = true := by
  decide +kernel
theorem c2814trlr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814trlr.values = true := by
  decide +kernel
theorem c2814trl_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2814trll c2814trlr (by decide +kernel) c2814trll_closed c2814trlr_closed
theorem c2814trrl_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814trrl.values = true := by
  decide +kernel
theorem c2814trrr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814trrr.values = true := by
  decide +kernel
theorem c2814trr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2814trrl c2814trrr (by decide +kernel) c2814trrl_closed c2814trrr_closed
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2814trl c2814trr (by decide +kernel) c2814trl_closed c2814trr_closed
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 14111055237
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc30ff00fc8f0f103f3433ce00f30f00c0033033f0000c3c0300003000f1
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 14111063237
noncomputable def c2816tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0300031c00c433f0000c3c0303c0c333f0
noncomputable def c2816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3730cd00f3400cd3c3c4000d3003430cd
noncomputable def c2816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2816tll c2816tlr
noncomputable def c2816trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fcb00f2c3f34cfcd003c8c0f2
noncomputable def c2816trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fccf3f0c3fc0f3fccf38303fcc0ff0f3f
noncomputable def c2816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2816trl c2816trr
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2816t⟩
theorem c2816tll_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tll.values = true := by
  decide +kernel
theorem c2816tlr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tlr.values = true := by
  decide +kernel
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2816tll c2816tlr (by decide +kernel) c2816tll_closed c2816tlr_closed
theorem c2816trl_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816trl.values = true := by
  decide +kernel
theorem c2816trr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816trr.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2816trl c2816trr (by decide +kernel) c2816trl_closed c2816trr_closed
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 14111079237
noncomputable def c2817tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cc003c7f00c30030f00c0c33333f03cfc3c030000c300300cfc3f3f0
noncomputable def c2817tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffcd00fcb3fcdf3f343fcd3ff340fcdc3f34f0f1303c7c0f1fc3c4cfcd
noncomputable def c2817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2817tll c2817tlr
noncomputable def c2817trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3f33cfff3ceccf38f3ce03cfcf3f2fcfc833f230fcbc3f2ccfc833ce
noncomputable def c2817trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fffc3fffc3fc03ffc0ffc30ffcc3fcff3f0fcff3f3fffcfcf0ff
noncomputable def c2817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249663) c2817trl c2817trr
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2817t⟩
theorem c2817tll_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tll.values = true := by
  decide +kernel
theorem c2817tlr_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tlr.values = true := by
  decide +kernel
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2817tll c2817tlr (by decide +kernel) c2817tll_closed c2817tlr_closed
theorem c2817trl_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817trl.values = true := by
  decide +kernel
theorem c2817trr_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817trr.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249663) c2817trl c2817trr (by decide +kernel) c2817trl_closed c2817trr_closed
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 14111095237
noncomputable def c2818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43ff03c030ff0cf0fc033f0000c3c03003cc3cff0
noncomputable def c2818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0ff380f3f0c3fc03f2033c4fff103f3433ce
noncomputable def c2818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2818tl c2818tr
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2818t⟩
theorem c2818tl_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818tl.values = true := by
  decide +kernel
theorem c2818tr_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818tr.values = true := by
  decide +kernel
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2818tl c2818tr (by decide +kernel) c2818tl_closed c2818tr_closed
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 14111103237
noncomputable def c2819tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c3ccf0f3cc0ff30f03c0fc30f0cc0f030000c3c030f30c0f330
noncomputable def c2819tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0c030c4f00c3f030f30cf3fc03ff0f0fc033f03cfc0fff0
noncomputable def c2819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c2819tll c2819tlr
noncomputable def c2819trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f343fcd0c3343ccd0cf34fff100c34fcf1003c4f0f13cfc40f0d
noncomputable def c2819trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fc333f03cfc3f3f0ff38303f033c803f20cf383c3f
noncomputable def c2819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2819trl c2819trr
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2819t⟩
theorem c2819tll_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tll.values = true := by
  decide +kernel
theorem c2819tlr_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tlr.values = true := by
  decide +kernel
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c2819tll c2819tlr (by decide +kernel) c2819tll_closed c2819tlr_closed
theorem c2819trl_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819trl.values = true := by
  decide +kernel
theorem c2819trr_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819trr.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2819trl c2819trr (by decide +kernel) c2819trl_closed c2819trr_closed
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 2) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 14111135237
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c4f0f10cf3333cc003c7000c3c03033f0000c3c030ccfc0c0cc
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30ff03cff0f3f33cfcc3f20cf3803f2c3ff4cffdc0fcb33ce
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 14111143237
noncomputable def c2821tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0313cfc3f3f03c033f0f0000c3c0303c3c033f0
noncomputable def c2821tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff433fd3cff4f0fd3c3c7f0f1fc0f7f0fd
noncomputable def c2821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2821tll c2821tlr
noncomputable def c2821trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3bf0ce0cf3803f20fff4fffdffff4f0ce
noncomputable def c2821trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcff3fffcfc0f3f0ccfcf33ffccfc3f3f
noncomputable def c2821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2821trl c2821trr
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2821t⟩
theorem c2821tll_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tll.values = true := by
  decide +kernel
theorem c2821tlr_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tlr.values = true := by
  decide +kernel
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2821tll c2821tlr (by decide +kernel) c2821tll_closed c2821tlr_closed
theorem c2821trl_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821trl.values = true := by
  decide +kernel
theorem c2821trr_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821trr.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2821trl c2821trr (by decide +kernel) c2821trl_closed c2821trr_closed
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 14111151237
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0c3fc0ffd00fc833ce3c03000f1000c3c0300cfc0f0f1
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 2) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 14111159237
noncomputable def c2823tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c033f3f0f003033f0000c30030f00c0f3f0
noncomputable def c2823tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff7f0f103ff7c0f13c333f0cc003c4f0f1
noncomputable def c2823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2823tll c2823tlr
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffc30ff3fcffff3ffc3fc0f3f3cf3bf3cefcfcbfffd00fc8f3f20cf383f3f
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2823t⟩
theorem c2823tll_closed : every (GhostNGram.checkLocal c2823M c2823S 2) c2823tll.values = true := by
  decide +kernel
theorem c2823tlr_closed : every (GhostNGram.checkLocal c2823M c2823S 2) c2823tlr.values = true := by
  decide +kernel
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 2) c2823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2823tll c2823tlr (by decide +kernel) c2823tll_closed c2823tlr_closed
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 2) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 2) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
