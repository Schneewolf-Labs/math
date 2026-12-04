import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c2994M : Machine 4 := unpackMachine4 789467377
noncomputable def c2994tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0033f030000333030000c3c0300c0c0f030
noncomputable def c2994tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0303c0ccf0300c0ccc030f00cfc033cc0c
noncomputable def c2994tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2994tlll c2994tllr
noncomputable def c2994tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c307f30100307fc013c007f0013f004f301
noncomputable def c2994tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33730cd3c337c0cd3c034fc0d0033430cd
noncomputable def c2994tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c2994tlrl c2994tlrr
noncomputable def c2994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261132) c2994tll c2994tlr
noncomputable def c2994trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003bc3320003bcc32f00c8f032fc0c80332
noncomputable def c2994trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330380c0ec3038f00ef0038300ecc03bf00e
noncomputable def c2994trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c2994trll c2994trlr
noncomputable def c2994trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3b330e3cc3bfc0e0f03b3c0e3f038330e
noncomputable def c2994trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cf33330c3cf3c33cc0cff0330f0cffc33
noncomputable def c2994trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2994trrl c2994trrr
noncomputable def c2994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c2994trl c2994trr
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 6 3 2 0xfcfcc3f00), c2994t⟩
theorem c2994tlll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlll.values = true := by
  decide +kernel
theorem c2994tllr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tllr.values = true := by
  decide +kernel
theorem c2994tll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2994tlll c2994tllr (by decide +kernel) c2994tlll_closed c2994tllr_closed
theorem c2994tlrl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlrl.values = true := by
  decide +kernel
theorem c2994tlrr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlrr.values = true := by
  decide +kernel
theorem c2994tlr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c2994tlrl c2994tlrr (by decide +kernel) c2994tlrl_closed c2994tlrr_closed
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261132) c2994tll c2994tlr (by decide +kernel) c2994tll_closed c2994tlr_closed
theorem c2994trll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trll.values = true := by
  decide +kernel
theorem c2994trlr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trlr.values = true := by
  decide +kernel
theorem c2994trl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c2994trll c2994trlr (by decide +kernel) c2994trll_closed c2994trlr_closed
theorem c2994trrl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trrl.values = true := by
  decide +kernel
theorem c2994trrr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trrr.values = true := by
  decide +kernel
theorem c2994trr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2994trrl c2994trrr (by decide +kernel) c2994trrl_closed c2994trrr_closed
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c2994trl c2994trr (by decide +kernel) c2994trl_closed c2994trr_closed
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 789467437
noncomputable def c2995tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330000f03c30cf0c03330cc0c00c30000c3c0300c0c3cc30
noncomputable def c2995tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdf0334f0c13c034fc0d3f004f301030f3cc3c3c00400c1
noncomputable def c2995tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c2995tll c2995tlr
noncomputable def c2995trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ec303b000e0c03b300e00ccbc332f3337c032f30c8000e
noncomputable def c2995trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cf3c33ccccc30f30cc3b330ecf038030ec0c3b3033
noncomputable def c2995tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2995trl c2995trr
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c2995t⟩
theorem c2995tll_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tll.values = true := by
  decide +kernel
theorem c2995tlr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tlr.values = true := by
  decide +kernel
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c2995tll c2995tlr (by decide +kernel) c2995tll_closed c2995tlr_closed
theorem c2995trl_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995trl.values = true := by
  decide +kernel
theorem c2995trr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995trr.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2995trl c2995trr (by decide +kernel) c2995trl_closed c2995trr_closed
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 789467457
noncomputable def c2996tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc004f001030f3cc3c0c004f030000f03030000c3c030cc0c3c03c
noncomputable def c2996tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdf0334f0c13c034fc0dccc04f301cf004fc010cc0400c1
noncomputable def c2996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c2996tll c2996tlr
noncomputable def c2996trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0380c0e3003bc00e0c03bc3320003bcc32cc337c03200ccb000e
noncomputable def c2996trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cf3033cf0cf3333cf038330e3303bcc0e0f03b330e
noncomputable def c2996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199694) c2996trl c2996trr
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c2996t⟩
theorem c2996tll_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tll.values = true := by
  decide +kernel
theorem c2996tlr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tlr.values = true := by
  decide +kernel
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c2996tll c2996tlr (by decide +kernel) c2996tll_closed c2996tlr_closed
theorem c2996trl_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996trl.values = true := by
  decide +kernel
theorem c2996trr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996trr.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199694) c2996trl c2996trr (by decide +kernel) c2996trl_closed c2996trr_closed
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 789467477
noncomputable def c2997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c80c1c307c0d30f3c3c00c003cc0f3c01
noncomputable def c2997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c2997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2997tl c2997tr
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2997t⟩
theorem c2997tl_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tl.values = true := by
  decide +kernel
theorem c2997tr_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997tr.values = true := by
  decide +kernel
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2997tl c2997tr (by decide +kernel) c2997tl_closed c2997tr_closed
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 789467497
noncomputable def c2998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80c1c307c0d30f3c3c00c003cc0f3c01
noncomputable def c2998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc0eccc8f32fccbc0e
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2998t⟩
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tl.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998tr.values = true := by
  decide +kernel
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 789467537
noncomputable def c2999tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc3cf00f00c3c3c3c33330003c0003cf30c0f030030c03030000c3c030cc0c03330
noncomputable def c2999tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3337cccdcc337c0cd0c334f0cd3f03403c13c03400c13f004f3013c30400cd
noncomputable def c2999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61441) c2999tll c2999tlr
noncomputable def c2999trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303b0c0e0c038c00ef003b300e0003bc33203ccbcc32ccf37c03200ccb000e
noncomputable def c2999trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3cc33f3ccccf3033cf0cc30f3ccc3b030e0cc3b3c0ef30383c0e00c38c0ce
noncomputable def c2999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c2999trl c2999trr
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 5 3 2 0xfcc3f00), c2999t⟩
theorem c2999tll_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tll.values = true := by
  decide +kernel
theorem c2999tlr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tlr.values = true := by
  decide +kernel
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61441) c2999tll c2999tlr (by decide +kernel) c2999tll_closed c2999tlr_closed
theorem c2999trl_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999trl.values = true := by
  decide +kernel
theorem c2999trr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999trr.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c2999trl c2999trr (by decide +kernel) c2999trl_closed c2999trr_closed
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 789467557
noncomputable def c3000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0df00c8f0c13cc0400c13c037cc3c3c007c03c000c0003c030f0fc01
noncomputable def c3000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f3cc3cf3c33ccc3b3033ccccc3c0ecf038300e00ccbc332cc038330e
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c3000t⟩
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tl.values = true := by
  decide +kernel
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tr.values = true := by
  decide +kernel
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 789467597
noncomputable def c3001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8300d3c037f00df00f0f001000c0003c300f000c1
noncomputable def c3001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f30c3cf30f33c3cf303300cc8300ecc03800f3
noncomputable def c3001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3001tl c3001tr
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c3001t⟩
theorem c3001tl_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001tl.values = true := by
  decide +kernel
theorem c3001tr_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001tr.values = true := by
  decide +kernel
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3001tl c3001tr (by decide +kernel) c3001tl_closed c3001tr_closed
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 792667217
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c034c0df0370c100c3c01030400d
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 795867217
noncomputable def c3003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb03230cbc32c307c0d00c3c010304032
noncomputable def c3003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3c038c0e3ccbf32003bc0e
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3003t⟩
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tl.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003tr.values = true := by
  decide +kernel
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 1) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 2079067217
noncomputable def c3004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3323c037f00df00c800c1000c300303c007c0c1
noncomputable def c3004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003ff0f30003f3033fccc8300ecc03830f3
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c3004t⟩
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tl.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tr.values = true := by
  decide +kernel
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 8479067217
noncomputable def c3005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c830cdcc33400c1000c0f0303c004f00d
noncomputable def c3005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003c30f30003c303330038300ecc03b3033
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c3005t⟩
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tl.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tr.values = true := by
  decide +kernel
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 14879067217
noncomputable def c3006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332c0c833233340cdc337ccdc307c010307c3000c0c303007c0d
noncomputable def c3006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc0fcc3ff3cfc3333cc03fc0cfc0e00cf00efcc800e3038c33
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3006t⟩
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tl.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006tr.values = true := by
  decide +kernel
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 1) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 805467217
noncomputable def c3007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c0d03370cdf0040c100c0c30f0c30c1
noncomputable def c3007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc3ef0f8c33fcc803e0ccb3323ccb03e
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3007t⟩
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tl.values = true := by
  decide +kernel
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007tr.values = true := by
  decide +kernel
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 808667217
noncomputable def c3008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf330f8f32fccbc3e0ccbc0dc0c80c100c3c01c307332
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3008t⟩
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008t.values = true := by
  decide +kernel
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 811867217
noncomputable def c3009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb032f0cb0c100c3c010307c0d
noncomputable def c3009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc3e3ccbf3230f8c33
noncomputable def c3009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3009tl c3009tr
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3009t⟩
theorem c3009tl_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tl.values = true := by
  decide +kernel
theorem c3009tr_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009tr.values = true := by
  decide +kernel
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3009tl c3009tr (by decide +kernel) c3009tl_closed c3009tr_closed
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 815067217
noncomputable def c3010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cfc3efcc8c3e30cf332c0c8332c304030f0040c1f034f32
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3010t⟩
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  decide +kernel
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 821467237
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc307cccf0040c103330cc00c000cc030ccc
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3e30cccf33ccbf32c0c8332ccc8c3e
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 821467257
noncomputable def c3012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300df0340c1c30400d3333ccc00c00ccc333c01
noncomputable def c3012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc3e30cccf33ccbf32c0c8332ccc8c3e
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3012t⟩
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tl.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012tr.values = true := by
  decide +kernel
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 821467277
noncomputable def c3013tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeddb67c0003d36d9f00000fa6df600006dad9e0000e4db67c0078edbb9a801e2fa6e6a00003e9fb1c00000000600f15009fb1c01e2026e6a0f15009b7d8
noncomputable def c3013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b773e45000f4dcf914078809b53d01e2fa6d4f40039373e4501e200014340006db3c1d0000000c804000536f2010000d6cc804078936fa29
noncomputable def c3013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1405662265857) c3013tll c3013tlr
noncomputable def c3013trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x30ddb5b3800c536d6ce3c554db76d8003edf4fc600304db5b3a2a38004fa63c544db76d80006de43823c540000e0800000643820000d990e08f15376ddb6
noncomputable def c3013trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d36f893000ed6ce24e2a38000483000e000e24c003936f8933c55b7d37ba2ab0004dfe01f9b6edb3807e3e9b6ce3c5400137b800b6df4dfe
noncomputable def c3013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33823504078) c3013trl c3013trr
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32461477197) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1f4dedbb0137b7d1ad9d36f26df4db5bb6936ddb5a00100018000), (unpackWindows 5 3 5 0xf13c55151c0038000), c3013t⟩
theorem c3013tll_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tll.values = true := by
  decide +kernel
theorem c3013tlr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tlr.values = true := by
  decide +kernel
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1405662265857) c3013tll c3013tlr (by decide +kernel) c3013tll_closed c3013tlr_closed
theorem c3013trl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013trl.values = true := by
  decide +kernel
theorem c3013trr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013trr.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33823504078) c3013trl c3013trr (by decide +kernel) c3013trl_closed c3013trr_closed
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32461477197) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 821467337
noncomputable def c3014tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfb9470f400049b1a1d000176c687400035b120151d20000804000000320101de0001434003ee4d8e0000126b63400005dad8d001df26de2a000000001803bd4026e47007793728a801df76de2a0003b6ed8e0
noncomputable def c3014tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xed6c5e4dea38000483000e000de4c07c49b76c60028dbb5b1807c13726c601f176ddb18ef536edbb67a8e0013698ef56e4dbb600000190e08077c9ad54501df76b5514ef500003820000d890e0800a6e4d6c6
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 997137469) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x13776de4db93726b62dbb7726ddad935a00100018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c3014t⟩
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tl.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tr.values = true := by
  decide +kernel
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 997137469) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 821467357
noncomputable def c3015tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77d59564901df285592407792b282900010ac8804077800050d01de025592547480002010000000c804000559591c00000000600ef5009591c0001285647000032b2201
noncomputable def c3015tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xecac9e4c003c2b27937a8e000120c0038003793000e4ac9e4c003b2acabe000f0ab2af9ea38004aa600000190e080005644382000e4ab2af8003d650abe
noncomputable def c3015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027839361922) c3015tl c3015tr
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4a15ab2a025615932b22565594215632ac255800100018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c3015t⟩
theorem c3015tl_closed : every (GhostNGram.checkLocal c3015M c3015S 2) c3015tl.values = true := by
  decide +kernel
theorem c3015tr_closed : every (GhostNGram.checkLocal c3015M c3015S 2) c3015tr.values = true := by
  decide +kernel
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 2) c3015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027839361922) c3015tl c3015tr (by decide +kernel) c3015tl_closed c3015tr_closed
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 821467377
noncomputable def c3016t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cf30330c3cc303e3cccbf332cc0fbc0323c037f00d3c004003000333c0cc003040332
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c3016t⟩
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 2) c3016t.values = true := by
  decide +kernel
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 821467437
noncomputable def c3017tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f33ff03ffc3cff03cfc00ff00ffc033f000fc3c3f0cc3c000303c0c030f03c3c333f0
noncomputable def c3017tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f34f0cd00f3430cd3ff04f00dcc33400c1f33f0f001f03f03f3ccfcf000fc033f00fc1
noncomputable def c3017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c3017tll c3017tlr
noncomputable def c3017trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfcfb303e0fcfbc03e03cc8c03e0c0fbc032cff34ffcdf3f3733cd3cf340fcd0ff340332
noncomputable def c3017trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30c3cc33f3f3ffb0ffe33ffb3033f0ffb03fe30ffbc0fec03f8c0fe00ff80ffe
noncomputable def c3017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c3017trl c3017trr
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0xfcc3f00), c3017t⟩
theorem c3017tll_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tll.values = true := by
  decide +kernel
theorem c3017tlr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tlr.values = true := by
  decide +kernel
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c3017tll c3017tlr (by decide +kernel) c3017tll_closed c3017tlr_closed
theorem c3017trl_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017trl.values = true := by
  decide +kernel
theorem c3017trr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017trr.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c3017trl c3017trr (by decide +kernel) c3017trl_closed c3017trr_closed
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 2) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 821467457
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340c1c304c0d33f3cfc00c00fcc3f3c01
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0f8c3333cff320ccb3323cc8c3e
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 821467477
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df0040c1c304cfc00c00fcc3f3cfc
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0f8c3333cff320ccb3323cc8c3e
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 821467537
noncomputable def c3020tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfb9c70f40004db1a1d000176c687400035b120151d20000804000000320101de0001434003ee6d8e0000136b63400005dad8d001df36de2a000000001803bd4026e67007793738a801df76de2a0003b6ed8e0
noncomputable def c3020tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xed6c5e4dea38000483000e000de4c07c4db76c60028dbb5b1807c13736c601f176ddb18ef536edbb67a8e0013698ef56e6dbb600000190e08077cdad54501df76b5514ef500003820000d890e0800a6e6d6c6
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 997137469) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x13776de6db93736b62dbb7736ddad9b5a00100018000), (unpackWindows 5 3 5 0xef3bd4f51c0038000), c3020t⟩
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tl.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020tr.values = true := by
  decide +kernel
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 2) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 997137469) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 821467557
noncomputable def c3021tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d36d9f051d200008040006dad9e0000e4db67c0003b76d9f001e3b6ee6a0078809b9b800000000600f15009fb9c00017a7ee70078de9b9b8
noncomputable def c3021tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e2027dd74003b773e45000f4dcf914078edad54d0001b6cf07407893f7a290000d6cc80400053f720101e200014340039373e45
noncomputable def c3021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c3021tll c3021tlr
noncomputable def c3021trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc136d6ce0030ddb5b38f15376ddb63c554db76d8003fef4fc60001fb90e0a2a38004fa63c540000e0800000643820000d990e08f15136ddb6
noncomputable def c3021trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf4fde24c0038003893000ed6ce24c00393f78933c5c00137f8f177ef4dfe01f8026db3807e6dbb6ce01f97a6db3a2a38000483
noncomputable def c3021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3308705486) c3021trl c3021trr
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32445691741) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xbd3e027ef4dedbb01374fdc9fbfef46b674db5bb6936ddb5a00100018000), (unpackWindows 5 3 5 0xf13c55151c0038000), c3021t⟩
theorem c3021tll_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tll.values = true := by
  decide +kernel
theorem c3021tlr_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tlr.values = true := by
  decide +kernel
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c3021tll c3021tlr (by decide +kernel) c3021tll_closed c3021tlr_closed
theorem c3021trl_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021trl.values = true := by
  decide +kernel
theorem c3021trr_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021trr.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3308705486) c3021trl c3021trr (by decide +kernel) c3021trl_closed c3021trr_closed
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 2) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32445691741) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 821467597
noncomputable def c3022tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b76d9f051d200008040006dad9e0000fb6b67c0078936d9f001e3b6ee6a0f1a809b9b800000000600f15009fb9c01e2d6ee6a000035ad9e0
noncomputable def c3022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c6a027dd74078b5ad54d01e3b6b55340789373e550001b6cf074003edb3e450000d6cc804078800050d0000d6cf074003b773e45
noncomputable def c3022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c3022tll c3022tlr
noncomputable def c3022trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x304db5b38f15376ddb60030d6b5b3800c6dad6ce3c54d6b76d8f156daddb600000190e0800036643828a8e0013e98f15136ddb6
noncomputable def c3022trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e24fdeaae2a38000483000e000e24c003b5b389301f8d6edb3807e6dbb6ce0030ddb5b3807e376d6ce3c78026db3a3570004dfe
noncomputable def c3022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33843238606) c3022trl c3022trr
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036429296514) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x13fb6edadd809b6b66ddb49b6edad6b5a00100018000), (unpackWindows 6 3 5 0xf1a80f13c55151c0038000), c3022t⟩
theorem c3022tll_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tll.values = true := by
  decide +kernel
theorem c3022tlr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tlr.values = true := by
  decide +kernel
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c3022tll c3022tlr (by decide +kernel) c3022tll_closed c3022tlr_closed
theorem c3022trl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trl.values = true := by
  decide +kernel
theorem c3022trr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trr.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33843238606) c3022trl c3022trr (by decide +kernel) c3022trl_closed c3022trr_closed
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036429296514) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 824667217
noncomputable def c3023tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c032fc03400cdf0337c0c1000c0f00100304f00d
noncomputable def c3023tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f3cc0fb30330c3cf003e3cccbf332000f8303e
noncomputable def c3023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3023tl c3023tr
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c3023t⟩
theorem c3023tl_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tl.values = true := by
  decide +kernel
theorem c3023tr_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023tr.values = true := by
  decide +kernel
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 2) c3023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3023tl c3023tr (by decide +kernel) c3023tl_closed c3023tr_closed
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 21311067217
noncomputable def c3024tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3340fc13c037f00dfcfc0f001000c003f03cfc000c1
noncomputable def c3024tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf32fff37c03200ccb3fcd3cf37f3cd0ff34ffcd
noncomputable def c3024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c3024tll c3024tlr
noncomputable def c3024trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cfcffecc0cc30f330ffbc3fe0c0fb303ef03f8cffe
noncomputable def c3024trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff3ffcffff3003fc3ff30cfccf3f3fcfcf3ff3
noncomputable def c3024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c3024trl c3024trr
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c3024t⟩
theorem c3024tll_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024tll.values = true := by
  decide +kernel
theorem c3024tlr_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024tlr.values = true := by
  decide +kernel
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c3024tll c3024tlr (by decide +kernel) c3024tll_closed c3024tlr_closed
theorem c3024trl_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024trl.values = true := by
  decide +kernel
theorem c3024trr_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024trr.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c3024trl c3024trr (by decide +kernel) c3024trl_closed c3024trr_closed
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 2) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 773475217
noncomputable def c3025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3c03bf32003b033cccbc0d0cc80c100c0c01c304f32
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3025t⟩
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  decide +kernel
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 776675217
noncomputable def c3026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32f034032c0cbc01030700100c000130070c1
noncomputable def c3026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0ccc33f0cf00e303bf32ccc8f32003bc0e
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3026t⟩
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tl.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tr.values = true := by
  decide +kernel
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 779875217
noncomputable def c3027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8032c0c833203070c100c0c01f007c0d
noncomputable def c3027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0ccc3333ccc0efcc800ec03bc0e
noncomputable def c3027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3027tl c3027tr
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3027t⟩
theorem c3027tl_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tl.values = true := by
  decide +kernel
theorem c3027tr_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027tr.values = true := by
  decide +kernel
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3027tl c3027tr (by decide +kernel) c3027tl_closed c3027tr_closed
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 783075217
noncomputable def c3028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3c03bf320038033cccbc0d0cc80c100c0c01c304f32
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3028t⟩
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  decide +kernel
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 2069475217
noncomputable def c3029tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc334f0cdfc037c0c13c03400cd00307f030cc0043030000c300303c0c0c0c1
noncomputable def c3029tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003ff0f30c3ccf0f30003cc00ef0038f33200cc83332fcccbc033
noncomputable def c3029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c3029tl c3029tr
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c3029t⟩
theorem c3029tl_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tl.values = true := by
  decide +kernel
theorem c3029tr_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029tr.values = true := by
  decide +kernel
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 2) c3029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c3029tl c3029tr (by decide +kernel) c3029tl_closed c3029tr_closed
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 5909475217
noncomputable def c3030tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc80407d7ddcfb08a920000804078fddc9a8000000006000007e9618001e202726a007d01dcfb0
noncomputable def c3030tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ab2ee7dd440039393d45000eee4f5174cc800073901e20001434078fe9650dd3320001c474ccbb9f739
noncomputable def c3030tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86782465) c3030tll c3030tlr
noncomputable def c3030trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c54000120cf1573eee663e99cfbb998f150004e2600000190e0800058643820001cfd2c78fa6000ee66
noncomputable def c3030trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e99cfbb3ccfa60004cf33e98003b3cc07d7ddc64f000f4b0e24c07d009c64f01f4077193cf1573f4cdb
noncomputable def c3030tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538579) c3030trl c3030trr
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1002044009) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x773ff7700ee009cfd2dcfd39f7000e00094b0c0018000), (unpackWindows 6 3 5 0x7d00f13e9878a80038000), c3030t⟩
theorem c3030tll_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tll.values = true := by
  decide +kernel
theorem c3030tlr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tlr.values = true := by
  decide +kernel
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86782465) c3030tll c3030tlr (by decide +kernel) c3030tll_closed c3030tlr_closed
theorem c3030trl_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030trl.values = true := by
  decide +kernel
theorem c3030trr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030trr.values = true := by
  decide +kernel
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538579) c3030trl c3030trr (by decide +kernel) c3030trl_closed c3030trr_closed
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 2) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1002044009) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 8469475217
noncomputable def c3031t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00ff00cc0332f003830f30033400c13c034f030000c03030cc00430cd
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c3031t⟩
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 2) c3031t.values = true := by
  decide +kernel
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 9749475217
noncomputable def c3032t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f33003fc00e00cc8000ef00cc00c13c0343001000c0f030cc00430cd
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c3032t⟩
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 2) c3032t.values = true := by
  decide +kernel
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 14869475217
noncomputable def c3033tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd0c33700cd3c03400cd303373001003073030000c030303c0c300c1
noncomputable def c3033tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00fcc03f0c3cf30f3000fcc00ef0038c33200ccb0332f0ccbc033
noncomputable def c3033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c3033tl c3033tr
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0xfcc3f0cc00), c3033t⟩
theorem c3033tl_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tl.values = true := by
  decide +kernel
theorem c3033tr_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033tr.values = true := by
  decide +kernel
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 2) c3033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c3033tl c3033tr (by decide +kernel) c3033tl_closed c3033tr_closed
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 16149475217
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c13c0343001000c030303c0c33001
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc30f3000ffc00e00cc8000e3003bc033
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 2) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 2) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 2) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 21269475217
noncomputable def c3035tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f003fc03ff03c3c003f0000c0f0300c3c033f0
noncomputable def c3035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd00f3433cd3cf3430cd003040fc13c034f0cd
noncomputable def c3035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c3035tll c3035tlr
noncomputable def c3035trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f0c3cc33f30ffcfc00e3ff34033203ccbc033
noncomputable def c3035trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffff0ffc0fff33ffc03ff003fcc0fff03fcc3ff
noncomputable def c3035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c3035trl c3035trr
noncomputable def c3035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c3035tl c3035tr
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3035t⟩
theorem c3035tll_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035tll.values = true := by
  decide +kernel
theorem c3035tlr_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035tlr.values = true := by
  decide +kernel
theorem c3035tl_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c3035tll c3035tlr (by decide +kernel) c3035tll_closed c3035tlr_closed
theorem c3035trl_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035trl.values = true := by
  decide +kernel
theorem c3035trr_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035trr.values = true := by
  decide +kernel
theorem c3035tr_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c3035trl c3035trr (by decide +kernel) c3035trl_closed c3035trr_closed
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 2) c3035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c3035tl c3035tr (by decide +kernel) c3035tl_closed c3035tr_closed
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 22549475217
noncomputable def c3036tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c034fc0d0030430c1cc3073001cf0040c30000c0f0303f0c33301
noncomputable def c3036tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f330ffcc33f0ccc30f300c3bc30e00ccbc00ef303bc033
noncomputable def c3036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3036tl c3036tr
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3f00), c3036t⟩
theorem c3036tl_closed : every (GhostNGram.checkLocal c3036M c3036S 2) c3036tl.values = true := by
  decide +kernel
theorem c3036tr_closed : every (GhostNGram.checkLocal c3036M c3036S 2) c3036tr.values = true := by
  decide +kernel
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 2) c3036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3036tl c3036tr (by decide +kernel) c3036tl_closed c3036tr_closed
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 25109475217
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3300fc0332f003bc03300304f00d000c0f030cc00430cd
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 2) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 792675217
noncomputable def c3038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32f03700d3034032c307c01030700100c0001300400d
noncomputable def c3038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330cc033c0cfc33303800ec038f320ccb332fccbc0e
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3038t⟩
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tl.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tr.values = true := by
  decide +kernel
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 795875217
noncomputable def c3039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8032c0c8c3203070c100c0c01f007c0d
noncomputable def c3039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03330cfc33c038c0e3ccbf32003bc0e
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3039t⟩
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  decide +kernel
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 2079075217
noncomputable def c3040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304f01fc040c1ccc0c0100c30300cc3c01
noncomputable def c3040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8f0df304c0df037f0d
noncomputable def c3040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3040tll c3040tlr
noncomputable def c3040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333c3bf0e00cc30ec038c0ef03b30e
noncomputable def c3040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303ccf3f0cf333c3cfcf3
noncomputable def c3040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c3040trl c3040trr
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c3040t⟩
theorem c3040tll_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tll.values = true := by
  decide +kernel
theorem c3040tlr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tlr.values = true := by
  decide +kernel
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3040tll c3040tlr (by decide +kernel) c3040tll_closed c3040tlr_closed
theorem c3040trl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040trl.values = true := by
  decide +kernel
theorem c3040trr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040trr.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c3040trl c3040trr (by decide +kernel) c3040trl_closed c3040trr_closed
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 14879075217
noncomputable def c3041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb33233340cdc337ccdc307c010307c3000c0c303007c0d
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00fccf3f3cf03f30cc033c0ccc0e003b00ef03bc33
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3041t⟩
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  decide +kernel
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 2085475217
noncomputable def c3042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f0340cdc3340c100c0c3030070c1
noncomputable def c3042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3f3cf03e3ccbf3200fb033
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3042t⟩
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tl.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tr.values = true := by
  decide +kernel
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 4645475217
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd00cb0cdf0340cd3337c010307c3000c0c3030070c1
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03ccf3c0ccc33f3cf03e30fbf32ccc8f3200fbc3e
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 14885475217
noncomputable def c3044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f0340cdc3340c100c0c3030070c1
noncomputable def c3044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3f3cf03e3ccbf3200fb033
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3044t⟩
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tl.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tr.values = true := by
  decide +kernel
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 17445475217
noncomputable def c3045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd30cb0cdf0340cd3337c010307c3000c0c3030070c1
noncomputable def c3045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccf3c0cfc33f3cf03e30fbf32ccc8f3200fbc3e
noncomputable def c3045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3045tl c3045tr
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3045t⟩
theorem c3045tl_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tl.values = true := by
  decide +kernel
theorem c3045tr_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045tr.values = true := by
  decide +kernel
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3045tl c3045tr (by decide +kernel) c3045tl_closed c3045tr_closed
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 808675217
noncomputable def c3046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3c0fbf3200fb033cccbc0d0cc80c100c0c01c304f32
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3046t⟩
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  decide +kernel
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 811875217
noncomputable def c3047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c833203070c100c0c01f007c0d
noncomputable def c3047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0cfc3333ccc3efcc803ec0fbc3e
noncomputable def c3047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3047tl c3047tr
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3047t⟩
theorem c3047tl_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tl.values = true := by
  decide +kernel
theorem c3047tr_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tr.values = true := by
  decide +kernel
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3047tl c3047tr (by decide +kernel) c3047tl_closed c3047tr_closed
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 815075217
noncomputable def c3048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32f034332ccc80c100c0c01f0070c1
noncomputable def c3048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cfc3e00fb03e30fb033
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3048t⟩
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tl.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tr.values = true := by
  decide +kernel
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 8501475217
noncomputable def c3049tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e2f1a3d7ab77c5f0c400392f1a3d00017646474000319120101de0001435ead8097c317a92000080400392ec8d0000f8bb2340077df178a80000000060007780978a8000176323200000003201
noncomputable def c3049tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e8025d91c07a5f1764700244bb191cef512ecdb33bd58bb36cc00962ec647000e000de4cef562f8bee3bd4000120cef50004ba600000190e0800032243823bd44be2fb8003b191793
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32176129349) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18be097c5f17012ec64717612ecbb1800100018000), (unpackWindows 4 3 5 0x1de77a80038000), c3049t⟩
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tl.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049tr.values = true := by
  decide +kernel
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 2) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32176129349) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 11061475217
noncomputable def c3050tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf37f00d0cf34f3cdcc00400c1000c0f0f0fc3c0f00d
noncomputable def c3050tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cf0f3fc3ccc0cff00fbc0330ccc8f332fccc830f3
noncomputable def c3050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3050tl c3050tr
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c3050t⟩
theorem c3050tl_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tl.values = true := by
  decide +kernel
theorem c3050tr_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tr.values = true := by
  decide +kernel
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3050tl c3050tr (by decide +kernel) c3050tl_closed c3050tr_closed
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 16181475217
noncomputable def c3051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f37c3cd00f37300d3c03703cdc030730010030730f0000c030f03c3c0300d
noncomputable def c3051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03fcc0ffcc3cfc0330c3cc00fff00fbc332300fb0332ccf34033230cc8c033
noncomputable def c3051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3051tl c3051tr
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0xfcc3f0cc00), c3051t⟩
theorem c3051tl_closed : every (GhostNGram.checkLocal c3051M c3051S 2) c3051tl.values = true := by
  decide +kernel
theorem c3051tr_closed : every (GhostNGram.checkLocal c3051M c3051S 2) c3051tr.values = true := by
  decide +kernel
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 2) c3051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3051tl c3051tr (by decide +kernel) c3051tl_closed c3051tr_closed
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 21301475217
noncomputable def c3052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff34f3cd03f34f0cd03f04f00d0cf3730010ffc0fff03cfc000303c3c033f003fc000c1
noncomputable def c3052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0fffc03f0cfcc3ff3f00cc033203ccbc03e0c3ccc0ff
noncomputable def c3052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c3052tl c3052tr
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3052t⟩
theorem c3052tl_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052tl.values = true := by
  decide +kernel
theorem c3052tr_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052tr.values = true := by
  decide +kernel
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c3052tl c3052tr (by decide +kernel) c3052tl_closed c3052tr_closed
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 25141475217
noncomputable def c3053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf37f3cd3c337f0cd0cf3400c13c037f0f0000c0f0f0cc007f00d
noncomputable def c3053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fff03fcf3f3fcfcfc03f3c3cff0f3f00fbc0330c3cc33f3
noncomputable def c3053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3053tl c3053tr
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c3053t⟩
theorem c3053tl_closed : every (GhostNGram.checkLocal c3053M c3053S 2) c3053tl.values = true := by
  decide +kernel
theorem c3053tr_closed : every (GhostNGram.checkLocal c3053M c3053S 2) c3053tr.values = true := by
  decide +kernel
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 2) c3053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3053tl c3053tr (by decide +kernel) c3053tl_closed c3053tr_closed
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 2104675217
noncomputable def c3054tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c1f030730010030700c1c03c00cf0000c30030003c30cf0
noncomputable def c3054tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc1ff307ccc10f3073cc1033070cc1cc304f0c1fc304ccc1
noncomputable def c3054tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c3054tlll c3054tllr
noncomputable def c3054tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc337330d3cc37f30dcc034f00dc0f04c3c1f0f07f00d
noncomputable def c3054tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ccbfccd00ccb03320f3373ccdc3334cccdf3334fccd
noncomputable def c3054tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c3054tlrl c3054tlrr
noncomputable def c3054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c3054tll c3054tlr
noncomputable def c3054trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f323fcc8cf32f3cc83f32fccc80f320cccb33323cccb0f32
noncomputable def c3054trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf8333ecccf8f33ec0cf8c33e300fbc03e00cfbc33e
noncomputable def c3054trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c3054trll c3054trlr
noncomputable def c3054trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cff0f3333cfccf30c3cf30f3f00ccc0f3f03ccf0f3
noncomputable def c3054trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c3c030fc0c3cc30f3cfcff3f3ff3cc33f3ccfcfc00f
noncomputable def c3054trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c3054trrl c3054trrr
noncomputable def c3054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c3054trl c3054trr
noncomputable def c3054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c3054tl c3054tr
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3054t⟩
theorem c3054tlll_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tlll.values = true := by
  decide +kernel
theorem c3054tllr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tllr.values = true := by
  decide +kernel
theorem c3054tll_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c3054tlll c3054tllr (by decide +kernel) c3054tlll_closed c3054tllr_closed
theorem c3054tlrl_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tlrl.values = true := by
  decide +kernel
theorem c3054tlrr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tlrr.values = true := by
  decide +kernel
theorem c3054tlr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c3054tlrl c3054tlrr (by decide +kernel) c3054tlrl_closed c3054tlrr_closed
theorem c3054tl_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c3054tll c3054tlr (by decide +kernel) c3054tll_closed c3054tlr_closed
theorem c3054trll_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054trll.values = true := by
  decide +kernel
theorem c3054trlr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054trlr.values = true := by
  decide +kernel
theorem c3054trl_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c3054trll c3054trlr (by decide +kernel) c3054trll_closed c3054trlr_closed
theorem c3054trrl_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054trrl.values = true := by
  decide +kernel
theorem c3054trrr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054trrr.values = true := by
  decide +kernel
theorem c3054trr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c3054trrl c3054trrr (by decide +kernel) c3054trrl_closed c3054trrr_closed
theorem c3054tr_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c3054trl c3054trr (by decide +kernel) c3054trl_closed c3054trr_closed
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 2) c3054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c3054tl c3054tr (by decide +kernel) c3054tl_closed c3054tr_closed
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 14907875217
noncomputable def c3055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32f3370cd3334332f0340c1c307c3000c0c3030040cd
noncomputable def c3055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f33cfcf3c0fc03ec0f8cf203cb0f2f3cb033
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3055t⟩
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tl.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tr.values = true := by
  decide +kernel
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 831075217
noncomputable def c3056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc0d0ccb0c100c0c010304c0d
noncomputable def c3056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033fcc803ec0f80f3
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3056t⟩
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tl.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tr.values = true := by
  decide +kernel
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 799091237
noncomputable def c3057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30c380330ccbc0dfc3400e0304c013c0733000c30303030cc1
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3057t⟩
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  decide +kernel
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 831091237
noncomputable def c3058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc33e03cff0df034f0d0cc8cc130300c1ccc0030c0c03300030c0d
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c3058t⟩
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  decide +kernel
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 779891257
noncomputable def c3059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0c1f037032c007c0100c0c0cf0300c1
noncomputable def c3059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3059t⟩
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tl.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tr.values = true := by
  decide +kernel
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 811891257
noncomputable def c3060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3ef037c010307c0c00c0c0cc004c32
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3060t⟩
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  decide +kernel
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 776691277
noncomputable def c3061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0c1f037032c007c0100c0c0cf0300c1
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3061t⟩
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tl.values = true := by
  decide +kernel
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 779891277
noncomputable def c3062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0c1f037c0100c0c0cf0300c1
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccc0eccc8f32fccbc0e
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3062t⟩
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tl.values = true := by
  decide +kernel
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 783091277
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0c1f0370323007c0100c0c0cf0300c1
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03330cccf3303bc0efcc800ec038033
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 789491277
noncomputable def c3064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80c1c307c0d3033c0c00c000cc033c01
noncomputable def c3064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f038c3333cff320ccb3323cc8c0e
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3064t⟩
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tl.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tr.values = true := by
  decide +kernel
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 792691277
noncomputable def c3065tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00d03304000d3c0043c0ccf03000c10c0303330cccc33030000c0303000cc3300c
noncomputable def c3065tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3cc3cc3cf3cc0cc300ecc03830f300cc8cccd300c8c0cd3cc3400cd03334c332
noncomputable def c3065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c3065tl c3065tr
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c3065t⟩
theorem c3065tl_closed : every (GhostNGram.checkLocal c3065M c3065S 2) c3065tl.values = true := by
  decide +kernel
theorem c3065tr_closed : every (GhostNGram.checkLocal c3065M c3065S 2) c3065tr.values = true := by
  decide +kernel
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 2) c3065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c3065tl c3065tr (by decide +kernel) c3065tl_closed c3065tr_closed
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 795891277
noncomputable def c3066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbc0d00cb032f0040c100c0c0cf0330c1
noncomputable def c3066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0e30cfc33003b00eccc8f32fcc8c0e
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3066t⟩
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  decide +kernel
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  decide +kernel
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 808691277
noncomputable def c3067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0c1f037c0100c0c0cf0300c1
noncomputable def c3067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccc3eccc8f32fccbc3e
noncomputable def c3067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3067tl c3067tr
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3067t⟩
theorem c3067tl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tl.values = true := by
  decide +kernel
theorem c3067tr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tr.values = true := by
  decide +kernel
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3067tl c3067tr (by decide +kernel) c3067tl_closed c3067tr_closed
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 811891277
noncomputable def c3068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c307c0dc0cbc0100c0c0cf0300c1
noncomputable def c3068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc3eccc8f32fccbc3e
noncomputable def c3068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3068tl c3068tr
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3068t⟩
theorem c3068tl_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068tl.values = true := by
  decide +kernel
theorem c3068tr_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068tr.values = true := by
  decide +kernel
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3068tl c3068tr (by decide +kernel) c3068tl_closed c3068tr_closed
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
