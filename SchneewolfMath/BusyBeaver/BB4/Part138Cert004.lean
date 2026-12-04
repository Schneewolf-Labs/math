import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c199M : Machine 4 := unpackMachine4 20587843397
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x304cc1cf330cc3330fccc0330f0cfc333000c303003c330c
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0cfcfc3f0fff3f3c0c33e300ccf23f043323fc8cc3
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 117443397
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3300ccc330cc03c30f000c3030ccc33f0
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c33233043c13f0433e
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 120643397
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330ccc10cc833ec03330c00c3030ccc00c1
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 7803843397
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30700ccc3333000c30300cc000c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3ccc3303c0030cc80f20cf8c03
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 20603843397
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc03040ccc03330cc3330f00fc333000c303003c33f0
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3c0ccc33f0c33e300c3320f04fc103c8303
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 127043397
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330cc03030c33e3304332000f30cc03030cccc0030c0c033000300c1
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 66251437
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33cc8332cccbf3203340c1c30403c00c0c30c0f30cd
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 95059437
noncomputable def c206tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b0a007acd8832801eb360f0a007acd89c2801eb361938000018000000000600f04800018054e00000600078000048c
noncomputable def c206tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20c5000050d629400008060c500002010000000c80670480037e83f6001e93927d8007a4e4ef6001e9393b0480037e8
noncomputable def c206tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282775618788) c206tlll c206tllr
noncomputable def c206tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20c98003d419c18000d4f7b06000353d62a6000f5067d8006f62501e0000d896138006f6253f6001bd897bd8006f625
noncomputable def c206tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20c500049aa9f603d67547bd80f59d5100000190e0a1380f59d519c183d67547b060f59d5101e03d67544fd80f59d51
noncomputable def c206tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032418860369) c206tlrl c206tlrr
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032402765069) c206tll c206tlr
noncomputable def c206trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf09eb3aec29f61acea6cbbd86b3a9b2000facebb0a1386b3a9b29c1800126abb0600049aa01e1acea6c8fd86b3a9b2
noncomputable def c206trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2706007ab4eef7bacebb0a0c5007ab4e3c1801ead38fdeeb3aec2ec27acebb0807eeb3aec284fbacebb0a7deeb3aec2
noncomputable def c206trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2682722168514) c206trll c206trlr
noncomputable def c206trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfd80f56a33ec183d5a8ac0780f56a3384e03d5a8ccf060f56a2b62a6000204e0c98000813000e000e04e7060f56a2b
noncomputable def c206trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bde8f5986b84fa3d661acfde8f5986b9f7a3d661afb098f5986bef603d5a8ccf098f5986b9c263d661ac07e8f5986b
noncomputable def c206trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2738057734707) c206trrl c206trrr
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4056060242766) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032402782634) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d640018000), (unpackWindows 21 3 5 0x77bd9f7a7ef613e80fdec27384cf09c19362a7dec27d81fb084e003c3b064e0c3c1906280038000), c206t⟩
theorem c206tlll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlll.values = true := by
  decide +kernel
theorem c206tllr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tllr.values = true := by
  decide +kernel
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282775618788) c206tlll c206tllr (by decide +kernel) c206tlll_closed c206tllr_closed
theorem c206tlrl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlrl.values = true := by
  decide +kernel
theorem c206tlrr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlrr.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032418860369) c206tlrl c206tlrr (by decide +kernel) c206tlrl_closed c206tlrr_closed
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032402765069) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trll.values = true := by
  decide +kernel
theorem c206trlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trlr.values = true := by
  decide +kernel
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2682722168514) c206trll c206trlr (by decide +kernel) c206trll_closed c206trlr_closed
theorem c206trrl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trrl.values = true := by
  decide +kernel
theorem c206trrr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trrr.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2738057734707) c206trrl c206trrr (by decide +kernel) c206trrl_closed c206trrr_closed
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4056060242766) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032402782634) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 127059437
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33c300f0033cc0cf030f0000c0c030cc0c330f0
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdc003400cdc033730c10030700c10c304000d
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033ec0cc8c33200cfb0032c0f34c3cd000c80332
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30cccc30f30c0cc30c00c30c3cc30f0cc3
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 72667437
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3340323307cc103340010304c3000c3030c0f30c1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33c3bf0e300c00e0c38f320ccb332fccb30e
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 79067437
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3000ccc3fccb3323cc800ec3370c1033703c00c0c300304332
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 88667437
noncomputable def c210tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc3f30c3c3c3000c303030c3330
noncomputable def c210tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf0f333c3cf303ccfc0ff0ffc0c3c
noncomputable def c210tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15600) c210tlll c210tllr
noncomputable def c210tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0100070013004ffc33f3cfccff3ffc
noncomputable def c210tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc13307cc13f040c1cc04f01fc070c1
noncomputable def c210tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c210tlrl c210tlrr
noncomputable def c210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c210tll c210tlr
noncomputable def c210trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3337ccd0f340cdc034c0df0370cd
noncomputable def c210trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8c32ff34032c0cbc32
noncomputable def c210trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c210trll c210trlr
noncomputable def c210trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce3c3bf0e033830ec038c0ef03b30e
noncomputable def c210trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0cf03cf38c03f00ff03
noncomputable def c210trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c210trrl c210trrr
noncomputable def c210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c210trl c210trr
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c210t⟩
theorem c210tlll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlll.values = true := by
  decide +kernel
theorem c210tllr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tllr.values = true := by
  decide +kernel
theorem c210tll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15600) c210tlll c210tllr (by decide +kernel) c210tlll_closed c210tllr_closed
theorem c210tlrl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlrl.values = true := by
  decide +kernel
theorem c210tlrr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlrr.values = true := by
  decide +kernel
theorem c210tlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c210tlrl c210tlrr (by decide +kernel) c210tlrl_closed c210tlrr_closed
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c210tll c210tlr (by decide +kernel) c210tll_closed c210tlr_closed
theorem c210trll_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trll.values = true := by
  decide +kernel
theorem c210trlr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trlr.values = true := by
  decide +kernel
theorem c210trl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c210trll c210trlr (by decide +kernel) c210trll_closed c210trlr_closed
theorem c210trrl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trrl.values = true := by
  decide +kernel
theorem c210trrr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trrr.values = true := by
  decide +kernel
theorem c210trr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c210trrl c210trrr (by decide +kernel) c210trrl_closed c210trrr_closed
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c210trl c210trr (by decide +kernel) c210trl_closed c210trr_closed
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 95067437
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f003330c00e3ccbf32000c33203370cd030403030c303cc307332
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 104667437
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f03e330ff32ccc8f3200fb0cdc3040cd300403030c303c0304332
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 111067437
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0cc8cc1f3040cdc0f00c100c303030c30c1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc30cfb33e3ccbf3200f8f3e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 127067437
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033703c00c0c3000f00c1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330c03eccc8f32fcc80c3
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1346275437
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c00ffccb3323cc8cc3c3370c1033703c00c0c300304332
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 5186275437
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330fcc3fccb3323cc8003c3370c1033703c00c0c300304332
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 11586275437
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3f30c0033ccbf32c00c33203370cd030403030c303cc307332
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 14146275437
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c03ffccb3323cc8cc3c3370c1033703c00c0c300304332
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 21826275437
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c03ffccb3323cc8cc3c3370c1033703c00c0c300304332
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 24386275437
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c1033703c00c0c3000f00c1
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3f30c0c3ccc8f32fccb0c3
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 66291437
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f33cf0ccfc33ff00ccc03f30000c3303000cc330f0
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30ccfcd00cc830c3303340ccd33cf000c103304c3cd
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 75899437
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c3303340332030383301000c33030300f000c1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 95099437
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3c30cf33ff0cf3c333f0300f33330cfcc00c30000c33030cf0c330f0
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30c3cc300cc80c0e0000ccccd30f3400c10cc043f0130334cfcd
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 107899437
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0337f30100304c0cdf00f03301000c33030300f0f301
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30ffc3e0c30cf0c3030f83c3e0ccc8f332fccc8fc3e
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 127099437
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0333c0c0f00fcc33f300c3c33c300ccc33030000c030300f0c33330
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c30cf00c3c000f0c03c330f0cff00ffc033f0cf3c0c3f0ccfc33ff0
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd00f34c0cd0ff0400cd033343f0100304330133cf0030103c0433c1
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c3cc30fc0c00c30c30c0c3e03cf80c3203f34cfcd00cc83303
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 66307437
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf320ccb332fccb0c1033703c00c0c3003070cd
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 85515437
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03c330f0cff030fc333f0cffc33f30303c00c30000c33030cf0c0ccf0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30c3cc303c3833030fc0ccccd33f343fc10030433c1303340332
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 88715437
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c3333033cc33f30330c33c30000c0c030cc0c0c330
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33ccffc0c03c330f333f0333c33cf030fc0cff0
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f34c0cd33334c3cd0f30433c10300400c10c3043fc1
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30cc0c3f030c30c300300cc8030e03c383c03
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 91915437
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc30c33030fc0c0332303340c3203c3833c1300f000c130fc00030cc0c0c0f033fc03fc1
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 95115437
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf000c133fc33ff0300f0ccf030fc00f30000c33030303c333f0
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c30f30c0c030cc0c3f0333f3403320cf043fc1303340f0e
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 104715437
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030c30cc0cd00cc80f3e300f000c1000c33030303c033c1
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 120715437
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3c00304cff0cffc0c03c333c0c3f0000c33030303c333f0
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c33030fc0c30c333f3403320cf043fc1303340f3e
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 66331437
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0f00c1c30703c00c0c30f0c0c3c
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff32330f33233f7cfd0cc8f32
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 72747437
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4c323307cc103f70010304c3000c3030c0f30c1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33c3bf0ef00cc0e0c38f320ccb332fccb30e
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 79147437
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3c00ccc3fccb3323cc8c0ec3f70c103f703c00c0c300304332
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 88747437
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330f7cc3d300f7c03d030f7c03c003073030000c3c030300f0f0c1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c33c30c330eccc38f0030cccb3332f03f7303200ccb300e
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 104747437
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc3e330ff32ccc8f3230fb0fdc3040fdf00403030c303c0304332
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 111147437
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0cc8cc1f3040fdc0f00c100c303030c30c1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc30cfb33e3ccbf3230f8f3e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 5186355437
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f330fcc3fccb3323ccb003c3f70c103f703c00c0c300304332
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 7746355437
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f330fcc33cc8332cccbf3203f40c1c30403c00c0c30c0f30fd
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 14146355437
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3040fdc3f703c00c0c30f0c00c1
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcc330fff320ccb3323cc8cc3
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 20546355437
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1c3f0cfcf3f0c3cf0f3c3000c0c30c0f00fc
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fff32330fcc30ccb332c3f4cfdf3f4f32
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 21826355437
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30cc3ffccb3323cc8cc3c3f70c103f703c00c0c300304332
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 24386355437
noncomputable def c244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f00fcc3f0cfcc0f0c3c00c0c30f0c3c3c
noncomputable def c244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f40c1cff0ffcfff30c1
noncomputable def c244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c244tll c244tlr
noncomputable def c244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccc3ccc8f32fccbcc3
noncomputable def c244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c244trl c244trr
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tll_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tll.values = true := by
  decide +kernel
theorem c244tlr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tlr.values = true := by
  decide +kernel
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c244tll c244tlr (by decide +kernel) c244tll_closed c244tlr_closed
theorem c244trl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244trl.values = true := by
  decide +kernel
theorem c244trr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244trr.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c244trl c244trr (by decide +kernel) c244trl_closed c244trr_closed
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 66371437
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f00ff00ffc33ff0fc0c033f0000c330303c0c333f0
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f0fc00ff0c3fc0c3f330fc3c0f3f03c303f0f0fc
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400c103f04c0fdcfff0fffc3cff3f3fc33ff3fffc
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc303cc830c30cf0ccffd3c3f7f0fd03ff40332
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 95179437
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc1300f0cf3c0030733f0000c3303003cc33ff0
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30c0c030c30c03320ff04c0fd33ff40f0e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 127179437
noncomputable def c247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0cf3c3c0f0c03ccc0f3f03c0ffc033f0ccfc0f030000c33030fc0c33ff0
noncomputable def c247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0733c1ffff33ffc3fff000c1fcff333fc3cff3f0fccc3f0f0fc30ff0cffc
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c247tll c247tlr
noncomputable def c247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff40ffdccff4c3fd0cff4f3fdfc3f730fd3c3f4c0fd0ff073fc10c3f403fd
noncomputable def c247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c3fc30f30c30c30330f3cc303cf8033203cc8fffd0fff73ffdffff4cf3e
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 6 3 2 0xfcfcc3300), c247t⟩
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tll.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlr.values = true := by
  decide +kernel
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trl.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trr.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1346387437
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203f70fd0cc80c100c0c30c0f30c1
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333cff2fcc83f2cfcbff2
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 5186387437
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0fd0ccb33203070c100c0c30c0f00fd
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcc3c03cccfffc80030fcb3f23fc8cc3
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 11586387437
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f4cf3c00304cc3ccffc0c03c30cf33cf0cfcc330f0cf0c00030cc0c00c30cccc333f0
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3f33cf3cf0fc3c0c0f0cc3cf0cf0c30c3ff20000c033230ff4cffd0cfc83cc3
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1346395437
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03070c1c3f4c3c03f3c3000c0c30c0f30fc
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3f0ffc3cf3fcc30f0ff32ccc8f32330f3c3
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 2626395437
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03070c1c3f4c3c03f3c3000c0c30c0f30fc
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3f0ffc3cf3fcc30f0ff32ccc8f32330f3c3
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 5186395437
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f3f4332c3f70c103f4cfdc3f0c3c03f3c3000c0c30c0f00c1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33c00f033c3cf3f0c3c3cf0ccc3fcc8003f30ffc3
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 7746395437
noncomputable def c254tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc33f300cfc333f0fc0c00f30000c330303c0c03f30
noncomputable def c254tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3303c3c0f3f03cfffc0c03c0ffc33ff03ffc0303c
noncomputable def c254tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c254tlll c254tllr
noncomputable def c254tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f030fccc3f0f0fcffcf000fc0fcf33f3c3fcf0c0fc
noncomputable def c254tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0c3fc0cff333fc3f3f3fcfc333f03cfccf3f003fc
noncomputable def c254tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c254tlrl c254tlrr
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c254tll c254tlr
noncomputable def c254trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400c103304c0fdcfff0fffc03ff0cffc0fff3fffc
noncomputable def c254trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff43ffdcfff4fffd333f40ffd3c3f7f0fd033f4cffd
noncomputable def c254trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c254trll c254trlr
noncomputable def c254trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c3fc3cff0c03cf0cf0f33c30c30c3cc300f0c0fc3
noncomputable def c254trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3c0fcfccf3cf3cffcf3ccfcf
noncomputable def c254trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13263) c254trrl c254trrr
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcfcc3300), c254t⟩
theorem c254tlll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlll.values = true := by
  decide +kernel
theorem c254tllr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tllr.values = true := by
  decide +kernel
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c254tlll c254tllr (by decide +kernel) c254tlll_closed c254tllr_closed
theorem c254tlrl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlrl.values = true := by
  decide +kernel
theorem c254tlrr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlrr.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c254tlrl c254tlrr (by decide +kernel) c254tlrl_closed c254tlrr_closed
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trll.values = true := by
  decide +kernel
theorem c254trlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trlr.values = true := by
  decide +kernel
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c254trll c254trlr (by decide +kernel) c254trll_closed c254trlr_closed
theorem c254trrl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trrl.values = true := by
  decide +kernel
theorem c254trrr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trrr.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13263) c254trrl c254trrr (by decide +kernel) c254trrl_closed c254trrr_closed
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 10306395437
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd00ccbc0fd00304c0fd0c3f7303c303f0f030000c33030300f3c0fc
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cf3cf0ff3c300f3c30c30cf0cff320fccb3f32ffccb33c3
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 14146395437
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd0304cfcf3f30c103f0c3cf0f3c3000c0c30c0f30fc
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcfc3ff0f3ff0f0ccc3f30cf320ccb332fccb3c3
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 15426395437
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03070c1c3f4c3c03f3c3000c0c30c0f30fc
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3f0ffc3cfffcc30f0ff32ccc8f32330f3c3
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 20546395437
noncomputable def c258tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f0c0fc300f3303c3c0f00ff00ffc0f030000c33030fc0c33ff0
noncomputable def c258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff03ffc3cff3f3fc03ff0c3fc0cff3f0fccc3f0f0fc00ff333fc
noncomputable def c258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c258tll c258tlr
noncomputable def c258trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff403323c3f7f0fd03ff4c0fd0c3f400c13fff3fffc03f0730fd
noncomputable def c258trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff30ffc33ffccffc3fc3cff0f33c30c30c33c303f0c03ff
noncomputable def c258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c258trl c258trr
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c258t⟩
theorem c258tll_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tll.values = true := by
  decide +kernel
theorem c258tlr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tlr.values = true := by
  decide +kernel
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c258tll c258tlr (by decide +kernel) c258tll_closed c258tlr_closed
theorem c258trl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trl.values = true := by
  decide +kernel
theorem c258trr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258trr.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c258trl c258trr (by decide +kernel) c258trl_closed c258trr_closed
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 24386395437
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3c3c03f303c00c0c30f0c0c3c
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304ffcf3f03fccff3ffc
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c259tll c259tlr
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffffc3cf0cfc30fffcc3fcc8cc3ccc8cfdf3f43323cc83c3
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 69443457
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c00e3ccbf32c03b0c10cc8c0100c303c0307332
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 72643457
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83323307cc100c8c01030703c00c303000070c1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf0efc38c03c03830e3ccbf32003b30e
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1355843457
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32f3040320cc80c1c30703c00c30303004cc1
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0ffc38c03330c30ecc3800e03cb0f2c038f0e
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 2635843457
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33230cbcc100cbc32c304c01030703c00c3030c004cc1
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30cc0ff00ff0e300ccc3cc3b00e0c3b0f2fcc80f20038f0e
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 3915843457
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccb032f3040320cc80c1c30703c00c30303004cc1
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0ffc38c03330c30ecc3800e03cb0f2c038f0e
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 5195843457
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332f304032ccc80c1c30703c00c30303004cc1
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0fc00cc03330f30e3c3b00ec3c800e0c3bf0e
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 7755843457
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323cc80323307cc10cc8c01030403c00c3030c0f30c1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0ffc38c03330c30ecc3800e03cb0f2c038f0e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 10315843457
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32f3040320cc80c1c30703c00c30303004cc1
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0ffc38c03330c30ecc3800e03cb0f2c038f0e
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 11595843457
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2fcc80f2ccc80320cc8f3233040c1c30703c00c30303007cc1
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cc0ff30fc03330c00fc00ff0e000f30ec03830e3c38c03
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 15435843457
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32c0cbcc100c8332c307c01030703c00c30303004cc1
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30cc3f300cf0efc38cc30c38c0ef03800e03cb0f2c03b30e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 16715843457
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbc32f3040320cc80c1c30703c00c30303004cc1
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc330ffc03fc38c03330c30ecc3800e03cb0f2c038f0e
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 17995843457
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332f304032ccc80c1c30703c00c30303004cc1
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3f300fc03330f30e3c3b00ec3c800e0c3bf0e
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 23115843457
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332f304032ccc80c1c30703c00c30303004cc1
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc330fcc03033b0ce330f30e3c3b00ec3c800e0c3bf0e
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 79043457
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c03bf320038003cccb0c10cc8c0100c303c0304f32
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 85467457
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f303c30f3c3000c303030c003c
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307f013007c013c040c1
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38f32fcc8332c334ccdf337332
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff0e330f30e303bc0e0c38f0e
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 85547457
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f303c30f3c3000c303030c003c
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307f013007c013c040c1
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38f32fcc8332c3f4cfdf3f7332
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff0e330f30e303bc0e0c38f0e
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 88643457
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc1cf0073301030043001cc0043c0130cf0c03c330f0cc30000c0c03030cc00001
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c3cc30c00c030e30c383c033003803320003b3cc1cc3043cc1000c8cc0e
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 91843457
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f0f33c0c3f0f03c3cf30303c0ccf0f0cc3cc3030cc3c030000c0c030330c0cf30
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cc13c3043cc10c3073f010030730c1cf004cf3ccc004cc3cf3fc0c03c30cf33301
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30e03038cc0e00cc80c320f0c8c00e000cb3fc13ff04f3c10cf0733c10ff043032
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c3cc30fc0c33033cc0cff030f00c30033c00ccf0e0cc380f0e0fc38fc03
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 95043457
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c130cc0c03c000c0c03000cc0c33c
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c0c030f00c30c300c38c30ecf3040332300383003
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 101467457
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f03e330ff32ccc8f3200fb0cdc3040cd300403030c303c0304332
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 101547457
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fdc0f0c0100c0c30f0c00c1
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc3ef0f8cc3fcc803e0ccb3323ccb03e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 104643457
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c03e3ccbf32c0fb0c10cc8c0100c303c0307332
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1387843457
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32f304c320cc80c1c30703c00c30303004cc1
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc0ffcfbc03330c33eccf803e33cbcf2c0f8f3e
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 2667843457
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c323307cc1f0c8c01030703c00c3030c0070c1
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f03fc033cfbf3e330f03e0cfbcf2fcc8cf200fb33e
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 3947843457
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323cc8c32f3070320cc80c1c30703c00c30303004cc1
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f03fc03fcf8c03330c33eccf803e33cbcf2c0f8f3e
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 5227843457
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332f304c32ccc80c1c30703c00c30303004cc1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc0fc00fc03330f33e3cfb03ef3c803e0cfbf3e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 7787843457
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f0c8332f3070c13304c32f007c3c300703c00c303030f00c1
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f330fcc3fcfb33e3cfbc03f0fb03e30fbcf2fcc8cf200f833e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 10347843457
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8c32f0cb33233040c1c30703c00c30303007cc1
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f03fc033cfbf3e330fc3e0cfb03ef3c803e30fb33e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 11627843457
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf2ccc8c320cc8f3233040c1c30703c00c30303007cc1
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0ff30fc03330c00fc00ff3e000f33ec0f833e3cf8c03
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 15467843457
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32f0cbcc130c8332c307c01030703c00c30303004cc1
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc3ff00cf3efcf8cc30cf8c3ef0f803e33cbcf2c0fb33e
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 16747843457
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbc32f304c320cc80c1c30703c00c30303004cc1
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc3ffcfbc03330c33eccf803e33cbcf2c0f8f3e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
