import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3233M : Machine 4 := unpackMachine4 15148877577
noncomputable def c3233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0ff0ffc3c3c03c0cf000c3c30fcc3cf0
noncomputable def c3233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f340f1f3f0ffcfff03f1
noncomputable def c3233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3233tll c3233tlr
noncomputable def c3233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfffef0cc333f3f83fe30f8f3e33f8ffe
noncomputable def c3233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffcfc3f0cfff3f
noncomputable def c3233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3233trl c3233trr
noncomputable def c3233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3233tl c3233tr
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3233t⟩
theorem c3233tll_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tll.values = true := by
  decide +kernel
theorem c3233tlr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tlr.values = true := by
  decide +kernel
theorem c3233tl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3233tll c3233tlr (by decide +kernel) c3233tll_closed c3233tlr_closed
theorem c3233trl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233trl.values = true := by
  decide +kernel
theorem c3233trr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233trr.values = true := by
  decide +kernel
theorem c3233tr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3233trl c3233trr (by decide +kernel) c3233trl_closed c3233trr_closed
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3233tl c3233tr (by decide +kernel) c3233tl_closed c3233tr_closed
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 15148893577
noncomputable def c3234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c3234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3234tl c3234tr
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3234t⟩
theorem c3234tl_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tl.values = true := by
  decide +kernel
theorem c3234tr_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tr.values = true := by
  decide +kernel
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3234tl c3234tr (by decide +kernel) c3234tl_closed c3234tr_closed
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 15148909577
noncomputable def c3235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c3235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffe33fbcfe0ffbffe
noncomputable def c3235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3235tl c3235tr
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3235t⟩
theorem c3235tl_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tl.values = true := by
  decide +kernel
theorem c3235tr_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tr.values = true := by
  decide +kernel
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3235tl c3235tr (by decide +kernel) c3235tl_closed c3235tr_closed
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 15148917577
noncomputable def c3236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c3236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3236tl c3236tr
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3236t⟩
theorem c3236tl_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tl.values = true := by
  decide +kernel
theorem c3236tr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tr.values = true := by
  decide +kernel
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3236tl c3236tr (by decide +kernel) c3236tl_closed c3236tr_closed
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 15148933577
noncomputable def c3237tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0f0fcfc3f3f03c000c3f0303c0f030fc
noncomputable def c3237tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f830fe3c3fbf0fdfcff000f13c3f4303e
noncomputable def c3237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c3237tll c3237tlr
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffcf0fffc0fc30fffc3fcf0333fffbfffe03ff833fe3cffbf3fe0fff8f03f
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3237t⟩
theorem c3237tll_closed : every (GhostNGram.checkLocal c3237M c3237S 2) c3237tll.values = true := by
  decide +kernel
theorem c3237tlr_closed : every (GhostNGram.checkLocal c3237M c3237S 2) c3237tlr.values = true := by
  decide +kernel
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 2) c3237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c3237tll c3237tlr (by decide +kernel) c3237tll_closed c3237tlr_closed
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 2) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 2) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 15148941577
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0fc4cfdf3f7cfcfff3c3c00c3c3033f00f1
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe30f8cfe0ffbc33
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 1) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 15148949577
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 15148957577
noncomputable def c3240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f4c3e33f3cfc00c3c30f0f00f1
noncomputable def c3240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f0ff8ffefff8cff
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3240t⟩
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tl.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tr.values = true := by
  decide +kernel
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 16428813577
noncomputable def c3241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcffef0f83fefffbc0d33c7cf1f3f0030c0c0cfc03c4c3e
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3241t⟩
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  decide +kernel
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 16428837577
noncomputable def c3242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd3037c0d0f37cfc03c7cf000c0cf033f30f1
noncomputable def c3242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3303ff0ff3ffbffe30f83fecffb033
noncomputable def c3242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c3242tl c3242tr
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3242t⟩
theorem c3242tl_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tl.values = true := by
  decide +kernel
theorem c3242tr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tr.values = true := by
  decide +kernel
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c3242tl c3242tr (by decide +kernel) c3242tl_closed c3242tr_closed
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 16428869577
noncomputable def c3243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cfc0d00c0cfc03c4c3e
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3243t⟩
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 1) c3243t.values = true := by
  decide +kernel
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 16428917577
noncomputable def c3244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef0cfc3d30fbcfc00c0cfc03c43fe
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3244t⟩
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  decide +kernel
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 16428933577
noncomputable def c3245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cfc3d00c0cfc03c4c3e
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3245t⟩
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  decide +kernel
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 16428941577
noncomputable def c3246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fdfcff403fd3c3f7f0fd0cff4f03dfc0f400f1000c030fc03fc430fd
noncomputable def c3246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cc30ff3c3fc03fe0cffbfffd0fff4fffd0c0f83ffe
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3246t⟩
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246tl.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246tr.values = true := by
  decide +kernel
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 2) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 16428957577
noncomputable def c3247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cfc3d00c0cfc03c4c3e
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3247t⟩
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  decide +kernel
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 17708805577
noncomputable def c3248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef0ccc3ef0fbcfc00c0cfc03c43fe
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3248t⟩
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  decide +kernel
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 18988805577
noncomputable def c3249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfffffbc33f0fcc3e0ffbcfc00c0cfc03c4ffe
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3249t⟩
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  decide +kernel
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 21549445577
noncomputable def c3250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f10f08c3e0ff0ffc00c03f033f00f1
noncomputable def c3250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff3ffbc33f0fccff
noncomputable def c3250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3250tl c3250tr
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3250t⟩
theorem c3250tl_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tl.values = true := by
  decide +kernel
theorem c3250tr_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250tr.values = true := by
  decide +kernel
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3250tl c3250tr (by decide +kernel) c3250tl_closed c3250tr_closed
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 21549765577
noncomputable def c3251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffff333fff330ffbc33f3ccc3e03c43c20ff00300cc0cfc3ff0f3e
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3251t⟩
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  decide +kernel
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 21550245577
noncomputable def c3252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f83fe0f08c3e3cf8ffc03c4cfc00c00f00ff03f1
noncomputable def c3252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff3f0cc333fccfc3f
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3252t⟩
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tl.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252tr.values = true := by
  decide +kernel
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 1) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 21551365577
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10fc83fc00c03f033f0ffc
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 1) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 21551525577
noncomputable def c3254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f10fc8ffc00c0cfc0ff00f1
noncomputable def c3254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3254t⟩
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tl.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tr.values = true := by
  decide +kernel
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 21551845577
noncomputable def c3255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10fc83fc00c03f033f0ffc
noncomputable def c3255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f30ff8ffef0cfc3f
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3255t⟩
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tl.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tr.values = true := by
  decide +kernel
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 22828837577
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcdf337ff133343cd0fc4cf1f3c7cfc00c0cfc03c4ff1
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0ffc0ffc3fc3fcffefffbcfef0f8cfe0ffbc33
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 22828853577
noncomputable def c3257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffcccfffccc3fef0cfcf330f80f10f34cfc00c03303ff0f3e
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3257t⟩
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257t.values = true := by
  decide +kernel
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 22828877577
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe0ff8c3e0f34fcd3cf80f10fc4cfc00c00f03ff0ccd
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffff3f0fff33f0cc333f3cc33f
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 22828893577
noncomputable def c3259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cc3fd00c0cfc03c4c3e
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3259t⟩
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  decide +kernel
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 22828909577
noncomputable def c3260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83fd3ff7ffd03c4cfd00c0cfcf3f3cfd
noncomputable def c3260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcffe33fbcfe0ffbffe
noncomputable def c3260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3260tl c3260tr
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3260t⟩
theorem c3260tl_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tl.values = true := by
  decide +kernel
theorem c3260tr_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tr.values = true := by
  decide +kernel
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3260tl c3260tr (by decide +kernel) c3260tl_closed c3260tr_closed
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 22828917577
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cc3fd00c0cfc03c4c3e
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 22828941577
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83fd3ff43f100c0cfc03c4cfd
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffef0cccff
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 22828957577
noncomputable def c3263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83fd3ff4c3e03c43f100c03f033f0cfd
noncomputable def c3263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c3263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c3263tl c3263tr
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3263t⟩
theorem c3263tl_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tl.values = true := by
  decide +kernel
theorem c3263tr_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263tr.values = true := by
  decide +kernel
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c3263tl c3263tr (by decide +kernel) c3263tl_closed c3263tr_closed
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 24108805577
noncomputable def c3264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff0ffbc3303c403033f0c3e
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3264t⟩
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  decide +kernel
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 25388805577
noncomputable def c3265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8c3e33f80f100c03f033f03f1
noncomputable def c3265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3265tl c3265tr
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3265t⟩
theorem c3265tl_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tl.values = true := by
  decide +kernel
theorem c3265tr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tr.values = true := by
  decide +kernel
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3265tl c3265tr (by decide +kernel) c3265tl_closed c3265tr_closed
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 2348805597
noncomputable def c3266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf103c4cf13ff03fccff3ffc33f00fcc3f03f000c3030c0f3cfc
noncomputable def c3266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03cff3ffcfccff3cfc3333cccfe30fbc3e3ff83f3
noncomputable def c3266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3266tl c3266tr
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3266t⟩
theorem c3266tl_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tl.values = true := by
  decide +kernel
theorem c3266tr_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266tr.values = true := by
  decide +kernel
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3266tl c3266tr (by decide +kernel) c3266tl_closed c3266tr_closed
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 3628813597
noncomputable def c3267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc7cff13ffc40ff1c03c7c0f1c3fc730fc000f030fcc0fc00030c00c003f0f0fc000f1
noncomputable def c3267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3cf00f3f03cf3c33c00f3c03cff0cffcff833feccff8303e0033700cdcc0f8f033
noncomputable def c3267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c3267tl c3267tr
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3267t⟩
theorem c3267tl_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267tl.values = true := by
  decide +kernel
theorem c3267tr_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267tr.values = true := by
  decide +kernel
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 2) c3267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c3267tl c3267tr (by decide +kernel) c3267tl_closed c3267tr_closed
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 3628829597
noncomputable def c3268tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x949278bf3600549e2fcd82c9278bf3600c500078d40000000060000280078a4000078bf2c136500078d4
noncomputable def c3268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x926c001d51400600075452a6c001d514b2945f9925000117e4a04002c5f9925016517e649652945f9925
noncomputable def c3268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3268tll c3268tlr
noncomputable def c3268tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x949203c6cfc05480f1b3f2c9203c6cfca9b00f17ab000003c585c00600f17ab926c03c5ead8aa800038394a478bd3980548000383016478bd3980c50000a9e4d940002a780029e2f4e62ca478bd39acaa8000383
noncomputable def c3268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3268tl c3268tr
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278bc0038000), (unpackWindows 13 3 5 0x49362a6d2948b2900b200189b280c54a492c9202a40028000), c3268t⟩
theorem c3268tll_closed : every (GhostNGram.checkLocal c3268M c3268S 2) c3268tll.values = true := by
  decide +kernel
theorem c3268tlr_closed : every (GhostNGram.checkLocal c3268M c3268S 2) c3268tlr.values = true := by
  decide +kernel
theorem c3268tl_closed : every (GhostNGram.checkLocal c3268M c3268S 2) c3268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3268tll c3268tlr (by decide +kernel) c3268tll_closed c3268tlr_closed
theorem c3268tr_closed : every (GhostNGram.checkLocal c3268M c3268S 2) c3268tr.values = true := by
  decide +kernel
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 2) c3268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3268tl c3268tr (by decide +kernel) c3268tl_closed c3268tr_closed
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 3628853597
noncomputable def c3269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3cffcccf3ef0cfcf30f340f10334cfc00c03303ff0c3e
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3269t⟩
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 1) c3269t.values = true := by
  decide +kernel
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 3628877597
noncomputable def c3270tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ab7992563d2756f36000000032810000ad8ca0536780078d4000000006000001d5b180000a001e2900549d5bcd8
noncomputable def c3270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6318ade5f240062b797c90318ade5f240060007545631eade6494a9b00077a97a6c001dea53660007545
noncomputable def c3270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53598460197) c3270tll c3270tlr
noncomputable def c3270trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeadb3b3ea0000e0c00000f16170001bcc985d8c79d5b4e6000a756d2393678000a9e031e756d3980548000383
noncomputable def c3270trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x63d203aadbd8c66f3263f015203aadbc0066f3263f7a6c03ab6cca9b00f163f7a6c03c58fc0c66f3263f
noncomputable def c3270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728803225011) c3270trl c3270trr
noncomputable def c3270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c3270tl c3270tr
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d5b56f203a80038000), (unpackWindows 12 3 5 0x7a6c54d9367b18f031ec6300c6000c63d202a40028000), c3270t⟩
theorem c3270tll_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270tll.values = true := by
  decide +kernel
theorem c3270tlr_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270tlr.values = true := by
  decide +kernel
theorem c3270tl_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53598460197) c3270tll c3270tlr (by decide +kernel) c3270tll_closed c3270tlr_closed
theorem c3270trl_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270trl.values = true := by
  decide +kernel
theorem c3270trr_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270trr.values = true := by
  decide +kernel
theorem c3270tr_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728803225011) c3270trl c3270trr (by decide +kernel) c3270trl_closed c3270trr_closed
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 2) c3270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c3270tl c3270tr (by decide +kernel) c3270tl_closed c3270tr_closed
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 3628893597
noncomputable def c3271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c0fd30fbc3333f00f100c0c3030f003d
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3271t⟩
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  decide +kernel
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 3628909597
noncomputable def c3272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf30fbc3303c403033f00fd
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3272t⟩
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  decide +kernel
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 3628933597
noncomputable def c3273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdf03f40ff103ff000f1f00f40ff03ffc003f0000c0f0f03cfc030fc
noncomputable def c3273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf03fccf0cf00f3c33fe0fff83ffd0cff7cffd0c0f8f033
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3273t⟩
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 2) c3273tl.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 2) c3273tr.values = true := by
  decide +kernel
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 2) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 3628957597
noncomputable def c3274tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff7cffd00ff400fdf03f7c3fd03fc43ffc003c430fc000c00ff00cff3c03d
noncomputable def c3274tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cf3ffccf0cf3cf3c03f33cfccf0330cff83ffe3c3cc0ff3
noncomputable def c3274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3274tl c3274tr
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3274t⟩
theorem c3274tl_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tl.values = true := by
  decide +kernel
theorem c3274tr_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274tr.values = true := by
  decide +kernel
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 2) c3274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3274tl c3274tr (by decide +kernel) c3274tl_closed c3274tr_closed
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 4908965597
noncomputable def c3275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c0fef0ccc0fc3c700200c0cfc03c4c3e
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3275t⟩
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  decide +kernel
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 4909125597
noncomputable def c3276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cff0ccc3e03f8c0fc0080f1c3c403100c0cfcc0c4c02
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3276t⟩
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  decide +kernel
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 4909285597
noncomputable def c3277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf03fbc33303c002c0080f100c0cfcc3c4c3e
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3277t⟩
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  decide +kernel
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 4909445597
noncomputable def c3278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc70020fc73f13fc7cfc03c70f000c00f033f30f1
noncomputable def c3278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03c3cfcf3c033f0cccfe03fb0fef3f8c0f
noncomputable def c3278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3278tl c3278tr
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3278t⟩
theorem c3278tl_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tl.values = true := by
  decide +kernel
theorem c3278tr_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278tr.values = true := by
  decide +kernel
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3278tl c3278tr (by decide +kernel) c3278tl_closed c3278tr_closed
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 4910085597
noncomputable def c3279tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc3713af6ad00074ebdab42af13af6ad1cdc4ebdab4000a0026ab0002cebdaac000000006000004ebd1800001daf4600002f6bdaac
noncomputable def c3279tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x57a32817370084eb730dc0213adc0000000ca0400700d3adc2af1daf6ad1cdc76bdab4c371daf6ad0abc0213adc
noncomputable def c3279tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003557044) c3279tlll c3279tllr
noncomputable def c3279tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30dc00008422af0086aed9cdc021abb6c370086aedb0dc000081a000a0001638002cebd58e000bdaf563800700dabb6
noncomputable def c3279tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cdc4ebd6d6c370084db580074ebd6d62af13af5b58abc02136d62af0034db59cdc00d36d6c370034db59cdc02136d6
noncomputable def c3279tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879086806) c3279tlrl c3279tlrr
noncomputable def c3279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983201149698) c3279tll c3279tlr
noncomputable def c3279trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15ed5c5db868010d620156000120c0000135717c371daf5b580e68006d62001ddaf5b58abc76bd6d67371daf5b597868010d62
noncomputable def c3279trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1786c275ee36e1a004313c055c275ee3039b09d7b8db868006c4f000069d7aec00057b5ebb5e1a001b13d7868010c4f
noncomputable def c3279trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61874375719) c3279trll c3279trlr
noncomputable def c3279trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe69a75c775e2e00427adb8b80109eb015669d71ddb86d7b5ee301575ed7b8c0e6d7b5ee35e1b5ed7b8c0eb80069eb
noncomputable def c3279trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b86d7b5c7701575ed71dc0e6d7b5c775e1b5ed71dd786c275c776e1a69d71dc055c275c77039b09d71ddb86c275c77
noncomputable def c3279trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1616680279159) c3279trrl c3279trrr
noncomputable def c3279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1891600129763) c3279trl c3279trr
noncomputable def c3279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3357673248470) c3279tl c3279tr
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1daf675ed7b584ea69d410980d3002000240030000), (unpackWindows 10 3 5 0x30dc39b82af00039b86af0d039a02ac0028000), c3279t⟩
theorem c3279tlll_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279tlll.values = true := by
  decide +kernel
theorem c3279tllr_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279tllr.values = true := by
  decide +kernel
theorem c3279tll_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003557044) c3279tlll c3279tllr (by decide +kernel) c3279tlll_closed c3279tllr_closed
theorem c3279tlrl_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279tlrl.values = true := by
  decide +kernel
theorem c3279tlrr_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279tlrr.values = true := by
  decide +kernel
theorem c3279tlr_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879086806) c3279tlrl c3279tlrr (by decide +kernel) c3279tlrl_closed c3279tlrr_closed
theorem c3279tl_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983201149698) c3279tll c3279tlr (by decide +kernel) c3279tll_closed c3279tlr_closed
theorem c3279trll_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279trll.values = true := by
  decide +kernel
theorem c3279trlr_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279trlr.values = true := by
  decide +kernel
theorem c3279trl_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61874375719) c3279trll c3279trlr (by decide +kernel) c3279trll_closed c3279trlr_closed
theorem c3279trrl_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279trrl.values = true := by
  decide +kernel
theorem c3279trrr_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279trrr.values = true := by
  decide +kernel
theorem c3279trr_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1616680279159) c3279trrl c3279trrr (by decide +kernel) c3279trrl_closed c3279trrr_closed
theorem c3279tr_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1891600129763) c3279trl c3279trr (by decide +kernel) c3279trl_closed c3279trr_closed
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 2) c3279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3357673248470) c3279tl c3279tr (by decide +kernel) c3279tl_closed c3279tr_closed
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 4910245597
noncomputable def c3280tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cda00003020000000ca040004ee3281736979de6d00075e779b42ae979de6d28da5e779b47368085e6d000700d79b42ae8085e6d000280099ac000000006000005e77180000b79de6b28da02179b4
noncomputable def c3280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x558000483736979ddb3a8da5e776ce001d79ddb39cda02176cea368085db38aba5e776cea368035db38aba00d76ce7368035db3a8da0000842000b79dd63a8da000081a001c0025b38aba02176ce
noncomputable def c3280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c3280tll c3280tlr
noncomputable def c3280trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b46cef3bd3039b3bcef4d746cef3bd36d1b0bcef4c0e6c2f3bd35d1b0bcef4c055cef3bd36d1a0042f4c0e68006bd35d1a0042f4c0001af3bbb00013bcdc5c0e68000a2700013bceeec055c2f3bd3
noncomputable def c3280trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b46cef3a5f039b3bce97d746cef3a5f6d1b0bce97c0e6c2f3a5f5d1b0bce97c055cef3a5f6d1a6bce97c0e69af3a5f5d1a6bce97db468010a5f6d1a001a97d7468010a5f01566bce97c055c2f3a5f
noncomputable def c3280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599472691807) c3280trl c3280trr
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1259287) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f3b821701af3bce1799af3002000240030000), (unpackWindows 10 3 5 0x28da39b42ae80039b46ae8d039a02ac0028000), c3280t⟩
theorem c3280tll_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tll.values = true := by
  decide +kernel
theorem c3280tlr_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tlr.values = true := by
  decide +kernel
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c3280tll c3280tlr (by decide +kernel) c3280tll_closed c3280tlr_closed
theorem c3280trl_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280trl.values = true := by
  decide +kernel
theorem c3280trr_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280trr.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599472691807) c3280trl c3280trr (by decide +kernel) c3280trl_closed c3280trr_closed
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1259287) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 4910725597
noncomputable def c3281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c70f1c0c8c3100c0cfcf3f3c31
noncomputable def c3281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0f03fb0fef0cc3cf
noncomputable def c3281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3281tl c3281tr
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3281t⟩
theorem c3281tl_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tl.values = true := by
  decide +kernel
theorem c3281tr_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281tr.values = true := by
  decide +kernel
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 1) c3281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3281tl c3281tr (by decide +kernel) c3281tl_closed c3281tr_closed
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 4910885597
noncomputable def c3282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb03230c80f100c0cfcf3f30f1
noncomputable def c3282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0f03fb0fef0cc3cf
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3282t⟩
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  decide +kernel
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 4911045597
noncomputable def c3283tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x736979de6d28da5e779b4001d79de6d1cda26379b4a36898de6d0aba5e779b4001c98de6d000280099ac000b79de6b1cda000989c000000006000005e77180a3680026270aba26379b4
noncomputable def c3283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x736979ddb3a8da5e776ce001d79ddb39cda26376cea36898ddb38aba5e776ce001c0025b38002de7758ea3680025b1a8da000038200013b8ca05cda0000382000a0001638aba26376ce
noncomputable def c3283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3283tll c3283tlr
noncomputable def c3283trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d1b1bcef4db46c6f3bd301571bcef4d7468131bd36d1a04c6f4c0e6c6f3bd300013bceeedb468000a2700011bceeec0004ef37170156000120c0000133717039a000289c0e68131bd3
noncomputable def c3283trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1746cef3a5f6d1b3bce97c055cef3a5f5d1b1bce97db46c6f3a5f039b3bce97db468131a5f01571bce97db46cef3bd3039b3bcef4d746cef3bd35d1a04c697c0e6c6f3a5f
noncomputable def c3283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23034018771) c3283trl c3283trr
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1873545266307) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dd31bcef38de604c40048000), (unpackWindows 10 3 5 0x28da39b42ae80039b46ae8d039a02ac0028000), c3283t⟩
theorem c3283tll_closed : every (GhostNGram.checkLocal c3283M c3283S 2) c3283tll.values = true := by
  decide +kernel
theorem c3283tlr_closed : every (GhostNGram.checkLocal c3283M c3283S 2) c3283tlr.values = true := by
  decide +kernel
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 2) c3283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3283tll c3283tlr (by decide +kernel) c3283tll_closed c3283tlr_closed
theorem c3283trl_closed : every (GhostNGram.checkLocal c3283M c3283S 2) c3283trl.values = true := by
  decide +kernel
theorem c3283trr_closed : every (GhostNGram.checkLocal c3283M c3283S 2) c3283trr.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 2) c3283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23034018771) c3283trl c3283trr (by decide +kernel) c3283trl_closed c3283trr_closed
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 2) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1873545266307) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 4911525597
noncomputable def c3284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33c7cf1c0c80f100c0cfcf3f30f1
noncomputable def c3284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0f03fb0fef0cc3cf
noncomputable def c3284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3284tl c3284tr
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3284t⟩
theorem c3284tl_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tl.values = true := by
  decide +kernel
theorem c3284tr_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tr.values = true := by
  decide +kernel
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3284tl c3284tr (by decide +kernel) c3284tl_closed c3284tr_closed
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 4911685597
noncomputable def c3285tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc371daf6ad0abc76bdab47371daf6ad0002f6bdaac0000000060000076bd180000a0026ab000776bdab4
noncomputable def c3285tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x73700000e08000000328100015e8ca05cdc26bdadcc5e40026b1000726bdadc2af09af6b730dc26bdadc
noncomputable def c3285tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2025345555140) c3285tlll c3285tllr
noncomputable def c3285tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x73709af5b5800726bd6d62af09af5b59cdc00096d6001c0025b58abc00096d6c3700025b59cdc00fbbb6001c03eeed8abc00fbbb675e40002278002800058e000a9af5638002f6bd58ec5e4000227b0dc00fbbb6
noncomputable def c3285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3357590684546) c3285tll c3285tlr
noncomputable def c3285trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3ae04d7b2db868000c2700015ed7aec0e68000c27000004d5c5c00057b57175e1a000309c05580004835e1a001f789b868007de2c371daf5b5800776bd6d62af1daf5b59cdc76bd6d6039a001f78af288000483
noncomputable def c3285trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6e1b5ed71dc0e6d7b5c775e1b5ed71ddb868135c77039a04d71dd7868135c7701575ed71ddb8b800796f03ae001e5bd78b800796f5e1b5ed7b8db8b8135ecb01575ed7b8c0e6d7b5ee36e1b5ed7b8c0558135c77
noncomputable def c3285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617995980491) c3285trl c3285trr
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3357631305430) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1daf535ed7b5026a00240038000), (unpackWindows 15 3 5 0x186e1cdc15786e2ebc5c0ebe2f275e40039b86af0d039a02ac0028000), c3285t⟩
theorem c3285tlll_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tlll.values = true := by
  decide +kernel
theorem c3285tllr_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tllr.values = true := by
  decide +kernel
theorem c3285tll_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2025345555140) c3285tlll c3285tllr (by decide +kernel) c3285tlll_closed c3285tllr_closed
theorem c3285tlr_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tlr.values = true := by
  decide +kernel
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3357590684546) c3285tll c3285tlr (by decide +kernel) c3285tll_closed c3285tlr_closed
theorem c3285trl_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285trl.values = true := by
  decide +kernel
theorem c3285trr_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285trr.values = true := by
  decide +kernel
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617995980491) c3285trl c3285trr (by decide +kernel) c3285trl_closed c3285trr_closed
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 2) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3357631305430) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 4911845597
noncomputable def c3286tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x726779b42ae803de6d1cda00f79b4a36803de6d0002de779ac000000006000005e77180000a00266b000700f79b4
noncomputable def c3286tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281a36979de6d1cda00099c4a3680026710aba5e779b4736899de6d28da26779b4001d79de6d1cda5e779b4
noncomputable def c3286tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737164097972) c3286tlll c3286tllr
noncomputable def c3286tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cda00096cea368000227800700096ce2ae80025b38002a67758e73680000e0a8da0000382000a0001638002de7758e
noncomputable def c3286tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaba5e776ce736899ddb3a8da26776ce001d79ddb3800726776ce2ae803ddb39cda00f76cea36803ddb38aba26776ce
noncomputable def c3286tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2807298037454) c3286tlrl c3286tlrr
noncomputable def c3286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82719361) c3286tll c3286tlr
noncomputable def c3286trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef3bbb039a000289d7468000a276d1a000289c0000133717a36979ddb3805580004836d22000120c0004ef3717
noncomputable def c3286trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17469ef3bd36d1a04cef4c0559ef3bd3039a7bcef4c0e68133bd3039a001ef4d7468007bd36d1a001ef4d7468133bd3
noncomputable def c3286trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82787259) c3286trll c3286trlr
noncomputable def c3286trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17468133a5f6d1a001e97c0558133a5f039a04ce97db46cef3bd301573bcef4c0e6cef3bd35d1b3bcef4d7468007a5f
noncomputable def c3286trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d1b3bce97c0e6cef3a5f5d1b3bce97db469ef3a5f01567bce97c0e69ef3a5f5d1a7bce97c055cef3a5f
noncomputable def c3286trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1874351831647) c3286trrl c3286trrr
noncomputable def c3286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1874383027155) c3286trl c3286trr
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982763333326) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e774cee03de7799ef3026600240038000), (unpackWindows 10 3 5 0x28da39b42ae80039b46ae8d039a02ac0028000), c3286t⟩
theorem c3286tlll_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tlll.values = true := by
  decide +kernel
theorem c3286tllr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tllr.values = true := by
  decide +kernel
theorem c3286tll_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737164097972) c3286tlll c3286tllr (by decide +kernel) c3286tlll_closed c3286tllr_closed
theorem c3286tlrl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tlrl.values = true := by
  decide +kernel
theorem c3286tlrr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tlrr.values = true := by
  decide +kernel
theorem c3286tlr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2807298037454) c3286tlrl c3286tlrr (by decide +kernel) c3286tlrl_closed c3286tlrr_closed
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82719361) c3286tll c3286tlr (by decide +kernel) c3286tll_closed c3286tlr_closed
theorem c3286trll_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trll.values = true := by
  decide +kernel
theorem c3286trlr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trlr.values = true := by
  decide +kernel
theorem c3286trl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82787259) c3286trll c3286trlr (by decide +kernel) c3286trll_closed c3286trlr_closed
theorem c3286trrl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trrl.values = true := by
  decide +kernel
theorem c3286trrr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trrr.values = true := by
  decide +kernel
theorem c3286trr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1874351831647) c3286trrl c3286trrr (by decide +kernel) c3286trrl_closed c3286trrr_closed
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1874383027155) c3286trl c3286trr (by decide +kernel) c3286trl_closed c3286trr_closed
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982763333326) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 6188869597
noncomputable def c3287tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3281000009d7e3281c330a00007de0043a900007de0663a900007de00020c00007de04f538dcebfdb00001001f73abc0000500007aa4000000000018000000dcebf18001538dcebfdb04e19801f73abc
noncomputable def c3287tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x153ddcebf4ee4f53ddcebf4ee00005dcebf48e0021d000074eec331d000074ee2a7a99d7fbee1ea7a99d7fbee100010000fbeb1c331d000fbb254e198000fbea9000a99d7fbee1000050000048e
noncomputable def c3287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2323578338085) c3287tll c3287tlr
noncomputable def c3287trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x20c00000c1f000003ee75fc3043a900000c1f663a900000c1fc330a00000c1f6615800000383041980000038387538000003834e19801f767f6000a900000383c75380000038300000000f5817
noncomputable def c3287trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x2a7a93ee75c7fea7a93ee75c7fea70c3ee75fe34e1980000756f000a93ee75c7f0020f000fb9dbc330f000fb9db0153801f73657ea70c000fbc4f00010000076574f53801f736572a70c3ee75fe3
noncomputable def c3287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 746619935898703) c3287trl c3287trr
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 68752467958) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0xdcebf000fb3ee7501f730000700000), (unpackWindows 19 4 5 0xc331d0021d4f53d0153d4e1984f5380153800010ea70c2a70c0020cc330a663a9043a9ea7a92a7a9000a90000500000), c3287t⟩
theorem c3287tll_closed : every (GhostNGram.checkLocal c3287M c3287S 3) c3287tll.values = true := by
  decide +kernel
theorem c3287tlr_closed : every (GhostNGram.checkLocal c3287M c3287S 3) c3287tlr.values = true := by
  decide +kernel
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 3) c3287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2323578338085) c3287tll c3287tlr (by decide +kernel) c3287tll_closed c3287tlr_closed
theorem c3287trl_closed : every (GhostNGram.checkLocal c3287M c3287S 3) c3287trl.values = true := by
  decide +kernel
theorem c3287trr_closed : every (GhostNGram.checkLocal c3287M c3287S 3) c3287trr.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 3) c3287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 746619935898703) c3287trl c3287trr (by decide +kernel) c3287trl_closed c3287trr_closed
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 3) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 68752467958) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 6188949597
noncomputable def c3288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3f8303e0c3f833fdc0fc4c3f1ccff700f1cc3f000f13c3c00030003c300f00c3f003f1
noncomputable def c3288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3cc3cf0cf3c03cfc033cc0cfc0f3cf00f0003f000ff00cf0ffe33ff800333c0cc00cf
noncomputable def c3288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c3288tl c3288tr
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3288t⟩
theorem c3288tl_closed : every (GhostNGram.checkLocal c3288M c3288S 2) c3288tl.values = true := by
  decide +kernel
theorem c3288tr_closed : every (GhostNGram.checkLocal c3288M c3288S 2) c3288tr.values = true := by
  decide +kernel
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 2) c3288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c3288tl c3288tr (by decide +kernel) c3288tl_closed c3288tr_closed
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 8748805597
noncomputable def c3289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc3cff0cff33f3cc0f130f8cfc00c03303ff0f3e
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3289t⟩
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  decide +kernel
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 10030245597
noncomputable def c3290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c4c023c0803100c0cfc3ff0331
noncomputable def c3290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcc00f0c3ff3330f8f3ef0cfcf3
noncomputable def c3290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c3290tl c3290tr
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3290t⟩
theorem c3290tl_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tl.values = true := by
  decide +kernel
theorem c3290tr_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290tr.values = true := by
  decide +kernel
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 1) c3290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c3290tl c3290tr (by decide +kernel) c3290tl_closed c3290tr_closed
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 10031845597
noncomputable def c3291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc8c3ef0cc0f100c0cfc0cc4cf2
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3291t⟩
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  decide +kernel
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 11308965597
noncomputable def c3292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10c08cfc00c00f00fc0ffc
noncomputable def c3292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03fccf0f3fcf333f8ffef0cfff3
noncomputable def c3292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3292tl c3292tr
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3292t⟩
theorem c3292tl_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292tl.values = true := by
  decide +kernel
theorem c3292tr_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292tr.values = true := by
  decide +kernel
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3292tl c3292tr (by decide +kernel) c3292tl_closed c3292tr_closed
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 11309125597
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf830230f80f100c0cfc3ff03f1
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf0f3fff33ffbc33f3cfc0f
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 1) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 11309285597
noncomputable def c3294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f833e3cf803e03083c230f83f13ff00f133f00300fc00fc0ff0302
noncomputable def c3294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf303fc0ff33cff3f3cc3f3f0cc3fe3ff8c3333cfff3
noncomputable def c3294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c3294tl c3294tr
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3294t⟩
theorem c3294tl_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tl.values = true := by
  decide +kernel
theorem c3294tr_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294tr.values = true := by
  decide +kernel
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 1) c3294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c3294tl c3294tr (by decide +kernel) c3294tl_closed c3294tr_closed
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 11309445597
noncomputable def c3295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f830230f8f3e3ff00f100c03f033f03f1
noncomputable def c3295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03fccf0f3c3f3f0cc0f3f3cfff3
noncomputable def c3295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3295tl c3295tr
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3295t⟩
theorem c3295tl_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tl.values = true := by
  decide +kernel
theorem c3295tr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tr.values = true := by
  decide +kernel
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3295tl c3295tr (by decide +kernel) c3295tl_closed c3295tr_closed
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 11309765597
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc3cff0cff33f3cc30230f8ffc00c0cfc03c4f3e
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 11310085597
noncomputable def c3297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff333cfbc33f3cc0020c08ffc00c0cfc03c4c3e
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3297t⟩
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  decide +kernel
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 11310245597
noncomputable def c3298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f830230f8f3e3ff00f100c00f033f03f1
noncomputable def c3298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0ff33c3cff3cfff300cfc33fccfc0f
noncomputable def c3298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3298tl c3298tr
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3298t⟩
theorem c3298tl_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298tl.values = true := by
  decide +kernel
theorem c3298tr_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298tr.values = true := by
  decide +kernel
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 1) c3298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3298tl c3298tr (by decide +kernel) c3298tl_closed c3298tr_closed
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 11310725597
noncomputable def c3299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cf83320fc4ff130f80f13ff3ffcf3f00300fc0cfc0ff0cf1
noncomputable def c3299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03cff3ffcfccff3cfc3333ccffe33fbcfefff83f3
noncomputable def c3299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3299tl c3299tr
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3299t⟩
theorem c3299tl_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299tl.values = true := by
  decide +kernel
theorem c3299tr_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299tr.values = true := by
  decide +kernel
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3299tl c3299tr (by decide +kernel) c3299tl_closed c3299tr_closed
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 11310885597
noncomputable def c3300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cf8ff20cc8cf230f80f13ff3ffcf3f00300fc0cfc0ff03f1
noncomputable def c3300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03cff3ffcfccff3cfc3333ccffe33fbcfefff83f3
noncomputable def c3300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c3300tl c3300tr
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3300t⟩
theorem c3300tl_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300tl.values = true := by
  decide +kernel
theorem c3300tr_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300tr.values = true := by
  decide +kernel
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 1) c3300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c3300tl c3300tr (by decide +kernel) c3300tl_closed c3300tr_closed
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 11311045597
noncomputable def c3301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e33f83f10cc8c3e0ff0ffc00c03f033f00f1
noncomputable def c3301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ff33c3cf0fccff3f0cccf3f3cfff3
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3301t⟩
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tl.values = true := by
  decide +kernel
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tr.values = true := by
  decide +kernel
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 11311365597
noncomputable def c3302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833230f8f3e3ff00f100c00f033f03f1
noncomputable def c3302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3fff3f0cff33f3cfc0f
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3302t⟩
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tl.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tr.values = true := by
  decide +kernel
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 11311525597
noncomputable def c3303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc3cff0cff33f3cc33230f8ffc00c0cfc03c4f3e
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3303t⟩
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  decide +kernel
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 11311685597
noncomputable def c3304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3cffcccf3ef0cfcf30fc833203c8ffc00c0cfc03c4c3e
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3304t⟩
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  decide +kernel
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 11311845597
noncomputable def c3305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833230f8f3e3ff00f100c03f033f03f1
noncomputable def c3305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0ff33c3cff3cfff3f0cff3303cfc0f
noncomputable def c3305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3305tl c3305tr
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3305t⟩
theorem c3305tl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tl.values = true := by
  decide +kernel
theorem c3305tr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tr.values = true := by
  decide +kernel
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3305tl c3305tr (by decide +kernel) c3305tl_closed c3305tr_closed
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 12588805597
noncomputable def c3306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc333cf8cfe3ff80f10fc4cfc00c00f03ff0c3e
noncomputable def c3306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3cf0ffc3fccf003cc0ffccfcf3ffcfc0f
noncomputable def c3306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c3306tl c3306tr
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3306t⟩
theorem c3306tl_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tl.values = true := by
  decide +kernel
theorem c3306tr_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tr.values = true := by
  decide +kernel
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c3306tl c3306tr (by decide +kernel) c3306tl_closed c3306tr_closed
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 15148805597
noncomputable def c3307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0cc3ff03c403033f0c3e
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3307t⟩
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  decide +kernel
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 16428813597
noncomputable def c3308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fcf0ff033fc00ff0f0fcfc3f0c3fcf03f3c03c303f00ff0000c3c030300f030fc
noncomputable def c3308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cdfc037f0f103fc430cd003c4fffcffff3cffc03ff0cffc0fff0f0f1
noncomputable def c3308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c3308tll c3308tlr
noncomputable def c3308trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f33c3cff0f3fc0cc3ffe3c0cc30f3fc0fbffcd0c0f83fcd3cf37f3cd3ff3433fe
noncomputable def c3308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3fff00ffffff33c3fc3ff3fcfcc0ff33ffcc33ff
noncomputable def c3308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c3308trl c3308trr
noncomputable def c3308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3308tl c3308tr
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3308t⟩
theorem c3308tll_closed : every (GhostNGram.checkLocal c3308M c3308S 2) c3308tll.values = true := by
  decide +kernel
theorem c3308tlr_closed : every (GhostNGram.checkLocal c3308M c3308S 2) c3308tlr.values = true := by
  decide +kernel
theorem c3308tl_closed : every (GhostNGram.checkLocal c3308M c3308S 2) c3308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c3308tll c3308tlr (by decide +kernel) c3308tll_closed c3308tlr_closed
theorem c3308trl_closed : every (GhostNGram.checkLocal c3308M c3308S 2) c3308trl.values = true := by
  decide +kernel
theorem c3308trr_closed : every (GhostNGram.checkLocal c3308M c3308S 2) c3308trr.values = true := by
  decide +kernel
theorem c3308tr_closed : every (GhostNGram.checkLocal c3308M c3308S 2) c3308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c3308trl c3308trr (by decide +kernel) c3308trl_closed c3308trr_closed
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 2) c3308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3308tl c3308tr (by decide +kernel) c3308tl_closed c3308tr_closed
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 16428853597
noncomputable def c3309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f037f00d0f034300d003c40ff13c03430fc3f0f0033c0c0f0003000fc0003c3c0f03cfc
noncomputable def c3309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcf0ff3f3fc00ff003cc0cf30c3fcfc330cff8f0330c0fbf30d0c3343ccd0f0f8f333
noncomputable def c3309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261133) c3309tl c3309tr
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c3309t⟩
theorem c3309tl_closed : every (GhostNGram.checkLocal c3309M c3309S 2) c3309tl.values = true := by
  decide +kernel
theorem c3309tr_closed : every (GhostNGram.checkLocal c3309M c3309S 2) c3309tr.values = true := by
  decide +kernel
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 2) c3309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261133) c3309tl c3309tr (by decide +kernel) c3309tl_closed c3309tr_closed
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 16428869597
noncomputable def c3310tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff103ff03ffc3fff003fc0cff030fc000c00ff03c3f0f3fc
noncomputable def c3310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f8033e3ff37ffcd0c0f8f3cdfcf37f0cd0c334f0cd0cf343fcd
noncomputable def c3310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c3310tll c3310tlr
noncomputable def c3310trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cc33f3fc0cc30f33c3cc33fe0fff83f3e3ccf80f3e3fcf8f033
noncomputable def c3310trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffcffff0cffcf3ff03ffffff33c3fc3ff3fcfcc0ff33ffcc03ff
noncomputable def c3310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c3310trl c3310trr
noncomputable def c3310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c3310tl c3310tr
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3310t⟩
theorem c3310tll_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310tll.values = true := by
  decide +kernel
theorem c3310tlr_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310tlr.values = true := by
  decide +kernel
theorem c3310tl_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c3310tll c3310tlr (by decide +kernel) c3310tll_closed c3310tlr_closed
theorem c3310trl_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310trl.values = true := by
  decide +kernel
theorem c3310trr_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310trr.values = true := by
  decide +kernel
theorem c3310tr_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c3310trl c3310trr (by decide +kernel) c3310trl_closed c3310trr_closed
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 2) c3310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c3310tl c3310tr (by decide +kernel) c3310tl_closed c3310tr_closed
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 16428877597
noncomputable def c3311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0cfcf3f0cf1
noncomputable def c3311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcf3ff0fbc330cfff3f
noncomputable def c3311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3311tl c3311tr
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3311t⟩
theorem c3311tl_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tl.values = true := by
  decide +kernel
theorem c3311tr_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311tr.values = true := by
  decide +kernel
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3311tl c3311tr (by decide +kernel) c3311tl_closed c3311tr_closed
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 16428893597
noncomputable def c3312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff30fbc33f3fccfd03c7c3d33f0030f0c3c3cf3f3cfd
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3312t⟩
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 1) c3312t.values = true := by
  decide +kernel
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 16428909597
noncomputable def c3313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fbc330ffccfdf3f7cfc00c0cfc03c4c3e
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3313t⟩
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  decide +kernel
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 16428933597
noncomputable def c3314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff033fc3cff0f0fc000c00ff00c3f003fc
noncomputable def c3314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff4f0fdfc3f7f03d3fff000f103fc430fd
noncomputable def c3314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c3314tll c3314tlr
noncomputable def c3314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffc0fff0fffc33ff3c3fc03ff3cffcf0330cff83ffeffff7f3fd0fff4fffd0c0f80ff3
noncomputable def c3314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3314tl c3314tr
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3314t⟩
theorem c3314tll_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tll.values = true := by
  decide +kernel
theorem c3314tlr_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tlr.values = true := by
  decide +kernel
theorem c3314tl_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c3314tll c3314tlr (by decide +kernel) c3314tll_closed c3314tlr_closed
theorem c3314tr_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314tr.values = true := by
  decide +kernel
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 2) c3314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3314tl c3314tr (by decide +kernel) c3314tl_closed c3314tr_closed
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
