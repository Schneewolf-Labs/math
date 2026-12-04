import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c319M : Machine 4 := unpackMachine4 14318629217
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c4c0cdf0334f0f0000c330303c0c3f0f0
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03e0cccb33323ccc8c0320cf3733cd3cf37c032
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c319tll c319tlr
noncomputable def c319trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fef3cf83f3ecfcf80f3e00cf8c33ef0cf8cf3e
noncomputable def c319trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ff33c33cf0f30c3cc00cf0030c30c33c3
noncomputable def c319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c319trl c319trr
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319trl_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trl.values = true := by
  decide +kernel
theorem c319trr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319trr.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 2) c319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c319trl c319trr (by decide +kernel) c319trl_closed c319trr_closed
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 15598629217
noncomputable def c320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff0f0c40f133c3cf000c0c30f0c0ff0
noncomputable def c320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8fcdff37032f3343cd03370cd33373cd
noncomputable def c320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c320tll c320tlr
noncomputable def c320trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3ec0f8c3eccc8f32fccbc3e
noncomputable def c320trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffffc330fccff330fcc3cff8c03f00cfc3
noncomputable def c320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c320trl c320trr
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c320t⟩
theorem c320tll_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tll.values = true := by
  decide +kernel
theorem c320tlr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tlr.values = true := by
  decide +kernel
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c320tll c320tlr (by decide +kernel) c320tll_closed c320tlr_closed
theorem c320trl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trl.values = true := by
  decide +kernel
theorem c320trr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trr.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c320trl c320trr (by decide +kernel) c320trl_closed c320trr_closed
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 16878629217
noncomputable def c321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fccbc320ccb3323f37fcdf3343cdcf37032
noncomputable def c321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c321tll c321tlr
noncomputable def c321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe300f0fef3fb3feccf8f3e30fbc3e0cfbf3e
noncomputable def c321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffff0cc3f330fcc33f0fc3f
noncomputable def c321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c321trl c321trr
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c321t⟩
theorem c321tll_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tll.values = true := by
  decide +kernel
theorem c321tlr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tlr.values = true := by
  decide +kernel
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c321tll c321tlr (by decide +kernel) c321tll_closed c321tlr_closed
theorem c321trl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321trl.values = true := by
  decide +kernel
theorem c321trr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321trr.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c321trl c321trr (by decide +kernel) c321trl_closed c321trr_closed
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 18158629217
noncomputable def c322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbfcd0f373cd3f37032
noncomputable def c322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c322tll c322tlr
noncomputable def c322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3fb3fe300cf3e30f833eccfbf3e
noncomputable def c322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ff30cfc3ff0fc3f
noncomputable def c322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c322trl c322trr
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c322t⟩
theorem c322tll_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tll.values = true := by
  decide +kernel
theorem c322tlr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tlr.values = true := by
  decide +kernel
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c322tll c322tlr (by decide +kernel) c322tll_closed c322tlr_closed
theorem c322trl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trl.values = true := by
  decide +kernel
theorem c322trr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322trr.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c322trl c322trr (by decide +kernel) c322trl_closed c322trr_closed
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 21998629217
noncomputable def c323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbfcd0f373cd3f37032
noncomputable def c323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c323tll c323tlr
noncomputable def c323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbf3ec3fb33ec0f8c3e0cf8f3e
noncomputable def c323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcfc3f00ccc3f30ffc3
noncomputable def c323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c323trl c323trr
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tll_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tll.values = true := by
  decide +kernel
theorem c323tlr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tlr.values = true := by
  decide +kernel
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c323tll c323tlr (by decide +kernel) c323tll_closed c323tlr_closed
theorem c323trl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trl.values = true := by
  decide +kernel
theorem c323trr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323trr.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c323trl c323trr (by decide +kernel) c323trl_closed c323trr_closed
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 23278629217
noncomputable def c324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323ccbfcd0f373cd3f37032
noncomputable def c324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c324tll c324tlr
noncomputable def c324trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe03fb0fe0ff8f3e30f833eccfbf3e
noncomputable def c324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcfc3f00ccc3f30ffc3
noncomputable def c324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c324trl c324trr
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c324t⟩
theorem c324tll_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tll.values = true := by
  decide +kernel
theorem c324tlr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tlr.values = true := by
  decide +kernel
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c324tll c324tlr (by decide +kernel) c324tll_closed c324tlr_closed
theorem c324trl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trl.values = true := by
  decide +kernel
theorem c324trr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324trr.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c324trl c324trr (by decide +kernel) c324trl_closed c324trr_closed
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 24558629217
noncomputable def c325tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f340f1c3c40cdf3c0ff000c0c3033c3ff0
noncomputable def c325tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf32c0f8c3e0ccb3323f37fcdc0c8f32
noncomputable def c325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c325tll c325tlr
noncomputable def c325trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3c3f83fe3cfbf3e03fb3fe
noncomputable def c325trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccff0fff3ff30fc0ffcf0cfc3ff0f0ff
noncomputable def c325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c325trl c325trr
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c325t⟩
theorem c325tll_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tll.values = true := by
  decide +kernel
theorem c325tlr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tlr.values = true := by
  decide +kernel
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c325tll c325tlr (by decide +kernel) c325tll_closed c325tlr_closed
theorem c325trl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325trl.values = true := by
  decide +kernel
theorem c325trr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325trr.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c325trl c325trr (by decide +kernel) c325trl_closed c325trr_closed
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 238637237
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cd30300f100c303030c30f1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0fc3e03cb0f230fbc03
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 238637277
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c3c8c3e0c0f03203370cd03c403030c0c0cc3c40f2
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 238637297
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80f100c0c3030330f1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc03c3c8c3ec00c303
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 238637357
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb00d03370cd03c70f100c0c30303000d
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c303cc0cf03c00cc03c3c8c3e000fc03
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 238637377
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203370cdc0c80f100c0c3030330f1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0cc0300fb03e30fbc03
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 238637497
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c3c8c3e0c0f03203370cd03c403030c0c3cc3c40f2
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 238637557
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c3c8c3e0c0f03203370cd03c403030c0c3cc3c40f2
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 24558677217
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec3f703230fb0f100c0c3003c40fd
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcfc3f00c3c3cf0ffc3
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 238693237
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e3c00c3ffd003c7c0fdf00c800cc00f30f3f0000c33030000300fcc
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 238693357
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf033300c3c0333ff0ccfc0f3f03ffc33cf0cc3c0f0f0cccc00030cc0c33c30cfcc0fcf0
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc73fcc3ff30f3cc3f33333cc03f300ccccc330f0cc3fc33330c3cc333f0c003333ccc
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00cbcffd0fff7c3fdf03f7ccfd0cff7cf3df0cf4333df30f400f1f00f4303d0f0f43f3d
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc0cfc033cc0c3c3e0ffc8303e3c00c33f20f3cbc3f20c3cbc332f3ccbc0f2f33cbcff2
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 238693437
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffcfc3f033fc3cff3f3f0fc0f3f030000c330303cfc0f0fc
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f0033fff7fffdf00c8f0fdfc3f400f13fff3fffcf03f43ffd
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 238693457
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e3c00c33fd0fff7c03203ff000f1000c330303cfc3c0fd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 1518701217
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c303030c0cf1
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfef00cc3e03f70fdc0cbc3e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 2798701217
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f7ff1cfc4ff1c0f7cf1c3c4cf1c0c403030c3c3003c43f1
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33fffef3f8ffef00fc3e30c8c3efff43fdcff4ffdc0c8cfe
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 4078701217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef00cc3ec3f703233fbff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 5358701217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00ccfe00cb03230fbcfe
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 9198701217
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb77caf14002be52bc5000acbbeeb4ab40003a9d015601d7284abc800cbc50000f95de540004aef281000177dde5400000032810000000060168380001800000fbbca040004a57795
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x58be5295f0163294a57c058b2ef95f0156000100d798800060f016377ca57c002be578be000b295e2f8002800058e0156065df94ab40000382000b77de2f8abc80038d6
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749022149) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1295df2bddf7032f2949f295df265de00300018000), (unpackWindows 5 3 5 0x1579015655a00028000), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749022149) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 10478701217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfef00fc3ec3f703230f8cfe
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 11758701217
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00c8ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc03003f00f000f00330f8cfef3f8c03
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 15598701217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdf0f4ff1ffc40fd0fc40f1c3c7c3000c0c30f0c73f1
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff00cffefffbc3f33fbc3230fbffdcff4ffdc0cbcfe
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 16878701217
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7ff103f4cfdcfc70f10fc7c3000c0c3003c4ff1
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff00cffefffbc3f33f8c3ef0fb0323ff7ffdf0cbcfe
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 18158701217
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfef00cc3ec3f703233fbff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 21998701217
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdffc40fd33f43f1cfc40f100c0c30c3c4ff1
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc03f0fccfef3fb0323ff7ffd30f8ffe
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 23278701217
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfef00cc3ec3f703233fbff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 24558701217
noncomputable def c350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3f80fec3f703230fb0fe
noncomputable def c350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c350tll c350tlr
noncomputable def c350trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfc3ff0c3c33ffbffef00f3c3
noncomputable def c350trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c350trl c350trr
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tll_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tll.values = true := by
  decide +kernel
theorem c350tlr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tlr.values = true := by
  decide +kernel
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c350tll c350tlr (by decide +kernel) c350tll_closed c350tlr_closed
theorem c350trl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trl.values = true := by
  decide +kernel
theorem c350trr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350trr.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c350trl c350trr (by decide +kernel) c350trl_closed c350trr_closed
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 238709237
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fff230fb3f2c0c83f23fc80fd03c70f1333003030c300cf3330fd
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 238709277
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e300fff20fcb3f23fcb03e
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 238709337
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x558074b74015746d2dd0abe8e8da645c1f46d1b60abe8003a642afada369900028e96d2c000ada5b4b00005b5218000000000601683800018000014b6a45170780746d8
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55800040301574b6a12cab80e967ea015601e7a88055d1b9ec22ae0da59fa8ab40000382000a0001638ab80e8dcbd0001a90ca04ab40003c9d2ae0da372f4002db5258e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x296d36961d2d46d003a5b526d1a3a340018000), (unpackWindows 5 3 5 0x1570015655a00028000), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 238709377
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80fdc3f7032f3300f100c0c3033330f1
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3e300fc030cfb33effcb03e30f8f3e
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 238709477
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0f8ff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c7032
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1518717217
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcf103f70fd03c70f100c303030c0cf1
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fcf0cfc3ff0fc03f0f80fec3f83c3
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 2798717217
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c3f4cfdf3f40f1c3c7c3000c0c30c0c40fd
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf303c3cfcf3f3c33f0fc0303fb0fe0f0ffc3
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 4078717217
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cfc3ff0c3c3c3fbc03cf0cc3ec3f7032c3c403030c00f103f40fe
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 5358717217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ec3f4032c0cb0f100c0c3003c40fd
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc3ff0c3c3c3fb003f00f3c3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 9198717217
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c3ec3f703200f803dc0f40f100c0c30c3c40fd
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0cc0f0f0f3c33f0f0c3330fc03c3f8c03030fcc3
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 10478717217
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec3f703200fb0f100c0c3003c40fd
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fcf0cfc3ff0fc0303fb0fe300c3c3
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 11758717217
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3f8032c0c8c3ec3c40fd00c0c3003c70fd
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ffc3003f00f0f0f3c3c00cc03f00cfc3
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 15598717217
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cbc32c3f4cfdf3f40f1c3c7c3000c0c30f0c40fd
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fc3ffcfff3c33f0fc0303fb0fe0f0ffc3
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 16878717217
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03fb03233f7cfdf0cb0f103f7c3000c0c3003c70fd
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff30ffc3fcfff3c33f0fc0333fbcfe0f0ffc3
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 18158717217
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcfc3ff0c3c3c3fbc03cf0cc3ec3f7032c3c403030c00f103f40fe
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 21998717217
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcfc3ff0c3c3c3fbc03cf0cc3ec3f7032c3c403030c00f103f40fe
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 23278717217
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcfc3ff0c3c3c3fbc03cf0cc3ec3f7032c3c403030c00f103f40fe
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 24558717217
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec3f703230fb0f100c0c3003c40fd
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcfc3f00c3c3cf0ffc3
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 239373237
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03c0c8c3e3f343cdcf37fcd03c40ccc333cf000c0cf000330f1
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 239373257
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03c0c8c3e3f343cdcf37fcdc3c70cc03c7cf000c0cf0033000d
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 239373277
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3e300f0323f37fcd00f83cd03c70f1033003033c3cf0c3333cd
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 239373337
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334cfcc003c4cccc03c30c0cc30f30fff03f3c0f3f00fcc00030030c033303c3c0030c
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff033f00cf3030f0fbcff20c0f8f003f33cbcf32f03cbcc320ff37c032f0ccbc3f2
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 239373437
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc03c703c30f00fc33c3cf000c0c30f0c003c
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00cfcdff37032f3343cd03370cd33373cd
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 239373457
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c7cf000c303033c00fc
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0c8c3ef0f8fcd30343cdcf37fcd
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 239373477
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc03ff373cd3f37032c3c70fc03c7cf000c0cf003f03cd
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 239381237
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403103c70f100300cc00c0cf0f3c30cc
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0c8c3230f8fcdc3343cdcf37fcd
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 239381257
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f1c3c40cc00c0cf0f3c30cc
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0c8c3230f8fcdc3343cdcf37fcd
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 239381277
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c400d03330cc00c0cf0f3c0031
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c03e30f8c03ff370320f373cd3f34c32
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 239381337
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc033000313c3c3f0f000333c3300c3c30330000c0033030cc330f0
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xdc00373cf13f3c7fcf1333c7ccf1c03c40cf1c33c43cf1
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf34c0320cf3733cd3cf3703cd30f37c0cdc0334c0cd00f37c3cd
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c3fc30ff33ecc00cf0030ccfb333e0c0cbc03e0c0f8f33e
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 239381437
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700d00c40f1c3c4c3c03f0cf000c3c30f3c30fc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00ffcdc0c8c320f373cdc334ccdf334fcd
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 239381457
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f103f30fc00c0cf0f3c0031
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f03230c8c3ecf34fcd03370cd0f37fcd
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 239381477
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f1c3c40fc00c0cf0f3c30fc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0c8c3230f8fcdc3343cdcf37fcd
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 1519389217
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c4cf1f3c7cf000c303033c00f1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fef00cc3e3f37fcdc0cbc3e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 14319389217
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c00f100c3c3033c30f1
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c03f00cc3eff37032c0f80fe
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 7919397217
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ccbcc32f0cc83fcd0333433cdf00c8fff03f3c0f3f00fcc00030030c033303c3c000f1
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf03c3cff0300c3cc0cf3f00c3c3e3c00fcff2f33cbc3f20c0f8f303
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 16879397217
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30fbfcdc0cbc03cf370f10f37cf000c0cf003c4fcd
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 239413337
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd03c3000f10cf34fcf0000c00c303c3c0fff0
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff030f0f8f0033f00fcff2f30cbcf32f0fc8303e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 239413357
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3103f300c3100cc40ccc000c0f0f003c3003cc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030cfc83ff20c0f830f20cf37c0320fcc83cf2
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 239421257
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e3c00c33cdf00c83f32030c400f1000c0f0f0033300f0d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0xf0c0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 239421357
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1030c4033103cc403cc000c0f0f0033300fcc
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030cfc83ff20c0f830f20cf37c0320fcc83cf2
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 239421437
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0030fcc8303e0ff340f0d0cf37c032030c43f3c033f0f3f0000c0f0f03ffc000f1
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 239421457
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d0f0340f0d0c03400f1000340c0d000c400fc033f0fcf0000c0f0f03ffc00c31
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f00cff030f0fbcff20c0f8f0030fcc83c32f3cc830320ff37c032f30cbc3f2
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1519429217
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3e0c0f8f03efcf3733cd3cf37c032cc3c400f10c3c4f0f0000c0c030fc3c033cd
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcf0f300fccf0ff0030cf0cf3c3f03fbff3e303fb3f3ef3cf83f3e3fcf8f003
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 5359429217
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f1003c433f1ccfc4f0f0000c0c0f0f03c3f0f0
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfbc0320c0fbf3cd0cf3733cd3cf370032
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fe303fbc0fe3c3f8ff3ef3cf83f3ecfcfbff3e
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ff3c3cc03f33c3f000cf0030cf0cf3c3
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 11759429217
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c83fcd000c803cd003c403f10cf34f3f00f3c0fcf03c3c00030003c030f0033c0fff0
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f83c3e03cfbcff2f33cbc3f20c0fbcf3203cc8cf3230cc80c32330cbcc32f0ccbc0f2
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c000f3003c33c33cc0cff030ff0c3c030c00cf00333ff8ccfe0f3f8c3fe0000cfc03
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfcf33f33cf3fc3ccf0fcfc3f30cfccc3cfc0f30c3c3c0f3c03ccc0fcf03cf30f
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 2) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 2) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 18159429217
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0f303f3c00ccf3e303f833c30c0fb33cdf00c800f1000c0f0f00cf340f3e
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23279429217
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3cc0fc0f3e303f8f0030cf37c032000c0f0f0003c4303e
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 24559429217
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0fcc0ff303f8f0030cf0fc0320c0f800f1000c0f0f00cf340f3e
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3300), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 7919437217
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c032003c433cd0ff34fcf0000c00c303c3c0fff0
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c00cfc033fc0c303ef3ccbc3f2f3fc83c3e
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 10479437217
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc32f3ccbc0320cf343fcd030c8fff0003c4f0f0000c000f03f3c003f1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff0f3fc0cf00f3f03c3cfe3c00c3c3ef3fc8303e0c3f8fc03
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 23279437217
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fcfcff3c00c303e0cff80f3ff00c80ff10cf3403f0000c0f0f0003c40cf2
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 239453237
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03c0c8c3e3ff43fdcff7ffd03c4cccf333cf000c0cf0c0330f1
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 239453257
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f13333cccc0c4c0c0330cf000c0c30f3c30cc
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00fffdc0c8c320ff73fdc0f40fdc3f4ffd
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 239453277
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3e300f0323ff7ffdc0f83fd03c70f1333003033c3cf0f3333fd
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 239453337
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c433fd3cf30f0cc3f330ffcc0cc30fff003030fcf0000c0f0f03cfc03f0c
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc0cff033c00c303e0f0f8fc03f0fcbc0f2f33cbc332f00cbcc32f3ccbcff2
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 239453357
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03c0c8c3e3ff7f3d0ff7ffd0cf7ccc03c7cf000c0cf03330f3d
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 239453377
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff70f10ff73fd3333ccc00c0cf0f3c00f1
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3ccf8f3ec0f8c3e0cfbf3e
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 239453437
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00f03230f8ffdf3f43fdfff40f133f3cfcf3c0030f0c0cf0f0f0cfd
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 239453457
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0cbc3230f8ffd33f7cfd0ff7ffd
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 239453477
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00f0323ff7ffd30fbcfc03c7cf000c0cf033f03fd
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 239453557
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc033ff7ffdc0cbcfc03c7cf000c0cf033f03fd
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 239461237
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c70f1c030ccc00c0cf0f3c3ccc
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0cbc3230f8ffdf3f43fdcff7ffd
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 239461257
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f7c3103c70f13333ccc00c0cf0f3c0c31
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f032f0c8c3ecff4ffd33f7cfd0ff7ffd
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 239461277
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f1c3c7c3d3333ccc00c0cf0f3c3c31
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f03e30f8c03fff70320ff73fd3ff7c32
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 239461337
noncomputable def c415tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36bc9e31a3c01767a5acb005dc696b2cdaf203c68f00005ad6a14000000006000005ad4180daf2001e8500568007ea0
noncomputable def c415tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xbb580f4b64daf36b468f0056d2d1ec8015b6b47b236bcc691a3cdaf348c68f36bcda31a3cdaf27a468f36bcd2d1a3c
noncomputable def c415tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3761525430844) c415tlll c415tllr
noncomputable def c415tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280fddb50000000ca040005a832812ed60003274002d2d6b6c2ed718d2d90bb5d234b642ed768d2d936bc8000281
noncomputable def c415tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdaf348d1f676bc9e347d9daf318d1f64bb5dad6cc52ed67a5b314bb5c696cc52ed74b5b3176bc80f47d9
noncomputable def c415tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765713845) c415tlrl c415tlrr
noncomputable def c415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 804666952548) c415tll c415tlr
noncomputable def c415trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xad4000038201774b457d405ddad15f55e4a0000e0b6bcdad67d9daf27a59f676bcc6967d9daf34b59f6405d80075f5
noncomputable def c415trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5e5e7a46349797d2318d25e5f68c63497979e318d2000b6b51a3979780078d25e5e03c6349797c6318d2
noncomputable def c415trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090318) c415trll c415trlr
noncomputable def c415trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xad91e968da5e5f48d2369797da348da5e5e7a5a3697979e348da5e5f4b46349797dad18d25e5e03d2369797c6348da
noncomputable def c415trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15b6b5a54c0568000403015b4b5a54d797dad68da2b651a5a369797d2d68da2b654b5a368ad95ad68da
noncomputable def c415trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1621289953498) c415trrl c415trrr
noncomputable def c415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1621289933010) c415trl c415trr
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3761546414041) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x5ad6a5ad1a58f4b5ad4b46948d231a1e3401e96b46968c6913d2368c6918c6313c6203c40038000), (unpackWindows 6 3 5 0x5ded79015a5dac0028000), c415t⟩
theorem c415tlll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlll.values = true := by
  decide +kernel
theorem c415tllr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tllr.values = true := by
  decide +kernel
theorem c415tll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3761525430844) c415tlll c415tllr (by decide +kernel) c415tlll_closed c415tllr_closed
theorem c415tlrl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlrl.values = true := by
  decide +kernel
theorem c415tlrr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlrr.values = true := by
  decide +kernel
theorem c415tlr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765713845) c415tlrl c415tlrr (by decide +kernel) c415tlrl_closed c415tlrr_closed
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 804666952548) c415tll c415tlr (by decide +kernel) c415tll_closed c415tlr_closed
theorem c415trll_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trll.values = true := by
  decide +kernel
theorem c415trlr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trlr.values = true := by
  decide +kernel
theorem c415trl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090318) c415trll c415trlr (by decide +kernel) c415trll_closed c415trlr_closed
theorem c415trrl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trrl.values = true := by
  decide +kernel
theorem c415trrr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trrr.values = true := by
  decide +kernel
theorem c415trr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1621289953498) c415trrl c415trrr (by decide +kernel) c415trrl_closed c415trrr_closed
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1621289933010) c415trl c415trr (by decide +kernel) c415trl_closed c415trr_closed
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3761546414041) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 239461357
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf40f133c7cf13333ccc00c0cf0f3c3c31
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00f032f0c8c3e0ff4ffdfcf4cfdf3f7ffd
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 239461377
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff4cfdc3c7c3df3f7cccf0c7cf000c0cf033300f1
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cc033cfbf3ef00cc3e0cfbc32fff7032c0fb33e
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 239461437
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0cbc3230f8ffd33f7cfd0ff7ffd
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 239461457
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3230fbffdf3f43fd3ff7032
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 239461477
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c0cf0f3c3cfc
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0fb0320ff4ffdfff7c32
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 239461557
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3230fbffdf3f43fd3ff7032
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 1519469217
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cf1f3c7cf000c303033c00f1
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfef00fc3efff703230f8cfe
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 14319469217
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7cf000c3c3033c00f1
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfef00fc3efff703230f8cfe
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 2799477217
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc03333cc3efff7032300f3fdc0f43fd03c403033c3cf0c3c4ffd
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 15599477217
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3efff7032f00fc3d0ff7cf000c0cf003c4ffd
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
