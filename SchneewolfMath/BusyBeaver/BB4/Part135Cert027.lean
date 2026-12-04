import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c3233M : Machine 4 := unpackMachine4 5355515217
noncomputable def c3233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb3323ff7ffdf3f43fdcff4032
noncomputable def c3233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3233tll c3233tlr
noncomputable def c3233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe000c3fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c3233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cfcf0cfc3ff0f0cf
noncomputable def c3233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3233trl c3233trr
noncomputable def c3233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3233tl c3233tr
noncomputable def c3233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3233t⟩
theorem c3233tll_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tll.values = true := by
  decide +kernel
theorem c3233tlr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tlr.values = true := by
  decide +kernel
theorem c3233tl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3233tll c3233tlr (by decide +kernel) c3233tll_closed c3233tlr_closed
theorem c3233trl_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233trl.values = true := by
  decide +kernel
theorem c3233trr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233trr.values = true := by
  decide +kernel
theorem c3233tr_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3233trl c3233trr (by decide +kernel) c3233trl_closed c3233trr_closed
theorem c3233t_closed : every (GhostNGram.checkLocal c3233M c3233S 1) c3233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3233tl c3233tr (by decide +kernel) c3233tl_closed c3233tr_closed
noncomputable def c3233 : VerifiedNonhalting4 := ⟨c3233M,
  GhostNGram.check_neverHalts c3233M c3233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3233t_closed)⟩
noncomputable def c3234M : Machine 4 := unpackMachine4 15595515217
noncomputable def c3234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83320ff4ffdfff40c133f4cf000c3c303fc3cfd
noncomputable def c3234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0f0c3fff3f83fef0f80fe33f8ffe
noncomputable def c3234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3234tl c3234tr
noncomputable def c3234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3234t⟩
theorem c3234tl_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tl.values = true := by
  decide +kernel
theorem c3234tr_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234tr.values = true := by
  decide +kernel
theorem c3234t_closed : every (GhostNGram.checkLocal c3234M c3234S 1) c3234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3234tl c3234tr (by decide +kernel) c3234tl_closed c3234tr_closed
noncomputable def c3234 : VerifiedNonhalting4 := ⟨c3234M,
  GhostNGram.check_neverHalts c3234M c3234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3234t_closed)⟩
noncomputable def c3235M : Machine 4 := unpackMachine4 16875515217
noncomputable def c3235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c3235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3235tl c3235tr
noncomputable def c3235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3235t⟩
theorem c3235tl_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tl.values = true := by
  decide +kernel
theorem c3235tr_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235tr.values = true := by
  decide +kernel
theorem c3235t_closed : every (GhostNGram.checkLocal c3235M c3235S 1) c3235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3235tl c3235tr (by decide +kernel) c3235tl_closed c3235tr_closed
noncomputable def c3235 : VerifiedNonhalting4 := ⟨c3235M,
  GhostNGram.check_neverHalts c3235M c3235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3235t_closed)⟩
noncomputable def c3236M : Machine 4 := unpackMachine4 18155515217
noncomputable def c3236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb3323ff7ffdf3f43fdcff7032
noncomputable def c3236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3236tll c3236tlr
noncomputable def c3236trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00c3fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c3236trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccffcf0cfc3ff0fcff
noncomputable def c3236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3236trl c3236trr
noncomputable def c3236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3236tl c3236tr
noncomputable def c3236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3236t⟩
theorem c3236tll_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tll.values = true := by
  decide +kernel
theorem c3236tlr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tlr.values = true := by
  decide +kernel
theorem c3236tl_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3236tll c3236tlr (by decide +kernel) c3236tll_closed c3236tlr_closed
theorem c3236trl_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236trl.values = true := by
  decide +kernel
theorem c3236trr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236trr.values = true := by
  decide +kernel
theorem c3236tr_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3236trl c3236trr (by decide +kernel) c3236trl_closed c3236trr_closed
theorem c3236t_closed : every (GhostNGram.checkLocal c3236M c3236S 1) c3236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3236tl c3236tr (by decide +kernel) c3236tl_closed c3236tr_closed
noncomputable def c3236 : VerifiedNonhalting4 := ⟨c3236M,
  GhostNGram.check_neverHalts c3236M c3236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3236t_closed)⟩
noncomputable def c3237M : Machine 4 := unpackMachine4 21995515217
noncomputable def c3237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c32f3f43fd3ff40c10f04cf000c3c303fc0cfd
noncomputable def c3237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c3237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3237tl c3237tr
noncomputable def c3237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3237t⟩
theorem c3237tl_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tl.values = true := by
  decide +kernel
theorem c3237tr_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237tr.values = true := by
  decide +kernel
theorem c3237t_closed : every (GhostNGram.checkLocal c3237M c3237S 1) c3237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3237tl c3237tr (by decide +kernel) c3237tl_closed c3237tr_closed
noncomputable def c3237 : VerifiedNonhalting4 := ⟨c3237M,
  GhostNGram.check_neverHalts c3237M c3237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3237t_closed)⟩
noncomputable def c3238M : Machine 4 := unpackMachine4 23275515217
noncomputable def c3238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe3c3f8f03efc0c80332fc0f8f0fdfc3f430f0000c3f0300030403fd
noncomputable def c3238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ffffff80fc30cffc0ffe0fff8f3fe00ff833fefcff8fffe
noncomputable def c3238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c3238tl c3238tr
noncomputable def c3238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3238t⟩
theorem c3238tl_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238tl.values = true := by
  decide +kernel
theorem c3238tr_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238tr.values = true := by
  decide +kernel
theorem c3238t_closed : every (GhostNGram.checkLocal c3238M c3238S 2) c3238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c3238tl c3238tr (by decide +kernel) c3238tl_closed c3238tr_closed
noncomputable def c3238 : VerifiedNonhalting4 := ⟨c3238M,
  GhostNGram.check_neverHalts c3238M c3238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3238t_closed)⟩
noncomputable def c3239M : Machine 4 := unpackMachine4 24555515217
noncomputable def c3239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230fbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcfff0ff8ffe03f8cfef3fbffe
noncomputable def c3239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3239tl c3239tr
noncomputable def c3239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3239t⟩
theorem c3239tl_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tl.values = true := by
  decide +kernel
theorem c3239tr_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239tr.values = true := by
  decide +kernel
theorem c3239t_closed : every (GhostNGram.checkLocal c3239M c3239S 1) c3239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3239tl c3239tr (by decide +kernel) c3239tl_closed c3239tr_closed
noncomputable def c3239 : VerifiedNonhalting4 := ⟨c3239M,
  GhostNGram.check_neverHalts c3239M c3239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3239t_closed)⟩
noncomputable def c3240M : Machine 4 := unpackMachine4 2798715217
noncomputable def c3240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc3ff0c004cf000c0c30f0c3cf0
noncomputable def c3240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb3fd3ff4cfdc0f40fdc3f43fd
noncomputable def c3240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c3240tll c3240tlr
noncomputable def c3240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03c3f83fecffb03e0ccb3323cc80fe
noncomputable def c3240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cc0f0f0f3c33f0cccf
noncomputable def c3240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c3240trl c3240trr
noncomputable def c3240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3240tl c3240tr
noncomputable def c3240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3240t⟩
theorem c3240tll_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tll.values = true := by
  decide +kernel
theorem c3240tlr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tlr.values = true := by
  decide +kernel
theorem c3240tl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c3240tll c3240tlr (by decide +kernel) c3240tll_closed c3240tlr_closed
theorem c3240trl_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240trl.values = true := by
  decide +kernel
theorem c3240trr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240trr.values = true := by
  decide +kernel
theorem c3240tr_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c3240trl c3240trr (by decide +kernel) c3240trl_closed c3240trr_closed
theorem c3240t_closed : every (GhostNGram.checkLocal c3240M c3240S 1) c3240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3240tl c3240tr (by decide +kernel) c3240tl_closed c3240tr_closed
noncomputable def c3240 : VerifiedNonhalting4 := ⟨c3240M,
  GhostNGram.check_neverHalts c3240M c3240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3240t_closed)⟩
noncomputable def c3241M : Machine 4 := unpackMachine4 4078715217
noncomputable def c3241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323ff70320ff40fdc3f73fd0304ff0ffc0cf000c0c30f3c30c1
noncomputable def c3241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cf303f3c33f0cccf300c3fecff80fe3ccb03ec3f83c3
noncomputable def c3241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3241tl c3241tr
noncomputable def c3241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3241t⟩
theorem c3241tl_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tl.values = true := by
  decide +kernel
theorem c3241tr_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241tr.values = true := by
  decide +kernel
theorem c3241t_closed : every (GhostNGram.checkLocal c3241M c3241S 1) c3241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3241tl c3241tr (by decide +kernel) c3241tl_closed c3241tr_closed
noncomputable def c3241 : VerifiedNonhalting4 := ⟨c3241M,
  GhostNGram.check_neverHalts c3241M c3241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3241t_closed)⟩
noncomputable def c3242M : Machine 4 := unpackMachine4 5358715217
noncomputable def c3242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c0c3033c0ff0
noncomputable def c3242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8ffdc3f43fdcff4032
noncomputable def c3242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3242tll c3242tlr
noncomputable def c3242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c003c3f83fecffb003
noncomputable def c3242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c3242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3242trl c3242trr
noncomputable def c3242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3242tl c3242tr
noncomputable def c3242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3242t⟩
theorem c3242tll_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tll.values = true := by
  decide +kernel
theorem c3242tlr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tlr.values = true := by
  decide +kernel
theorem c3242tl_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3242tll c3242tlr (by decide +kernel) c3242tll_closed c3242tlr_closed
theorem c3242trl_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242trl.values = true := by
  decide +kernel
theorem c3242trr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242trr.values = true := by
  decide +kernel
theorem c3242tr_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3242trl c3242trr (by decide +kernel) c3242trl_closed c3242trr_closed
theorem c3242t_closed : every (GhostNGram.checkLocal c3242M c3242S 1) c3242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3242tl c3242tr (by decide +kernel) c3242tl_closed c3242tr_closed
noncomputable def c3242 : VerifiedNonhalting4 := ⟨c3242M,
  GhostNGram.check_neverHalts c3242M c3242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3242t_closed)⟩
noncomputable def c3243M : Machine 4 := unpackMachine4 9198715217
noncomputable def c3243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332300f8c0fd00ff4c03200304c03d000c330300c3c0033d
noncomputable def c3243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300f0c33c33c3ccf0c0fc30c30f30c3303f803fecc00c0cc3
noncomputable def c3243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c3243tl c3243tr
noncomputable def c3243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c3243t⟩
theorem c3243tl_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tl.values = true := by
  decide +kernel
theorem c3243tr_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243tr.values = true := by
  decide +kernel
theorem c3243t_closed : every (GhostNGram.checkLocal c3243M c3243S 2) c3243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c3243tl c3243tr (by decide +kernel) c3243tl_closed c3243tr_closed
noncomputable def c3243 : VerifiedNonhalting4 := ⟨c3243M,
  GhostNGram.check_neverHalts c3243M c3243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3243t_closed)⟩
noncomputable def c3244M : Machine 4 := unpackMachine4 10478715217
noncomputable def c3244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c0c3033c0ff0
noncomputable def c3244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8ffdc3f43fdcff7032
noncomputable def c3244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3244tll c3244tlr
noncomputable def c3244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fec0f833eccfb0fe
noncomputable def c3244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cc0f0f0f3c33f0cccf
noncomputable def c3244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c3244trl c3244trr
noncomputable def c3244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3244tl c3244tr
noncomputable def c3244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3244t⟩
theorem c3244tll_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tll.values = true := by
  decide +kernel
theorem c3244tlr_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tlr.values = true := by
  decide +kernel
theorem c3244tl_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3244tll c3244tlr (by decide +kernel) c3244tll_closed c3244tlr_closed
theorem c3244trl_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244trl.values = true := by
  decide +kernel
theorem c3244trr_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244trr.values = true := by
  decide +kernel
theorem c3244tr_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c3244trl c3244trr (by decide +kernel) c3244trl_closed c3244trr_closed
theorem c3244t_closed : every (GhostNGram.checkLocal c3244M c3244S 1) c3244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3244tl c3244tr (by decide +kernel) c3244tl_closed c3244tr_closed
noncomputable def c3244 : VerifiedNonhalting4 := ⟨c3244M,
  GhostNGram.check_neverHalts c3244M c3244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3244t_closed)⟩
noncomputable def c3245M : Machine 4 := unpackMachine4 11758715217
noncomputable def c3245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80fd0ff403233c0ff000c0c303cc00c1
noncomputable def c3245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3cf0f333c00f0ff80030f0cc0f
noncomputable def c3245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c3245tl c3245tr
noncomputable def c3245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3245t⟩
theorem c3245tl_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tl.values = true := by
  decide +kernel
theorem c3245tr_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245tr.values = true := by
  decide +kernel
theorem c3245t_closed : every (GhostNGram.checkLocal c3245M c3245S 1) c3245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c3245tl c3245tr (by decide +kernel) c3245tl_closed c3245tr_closed
noncomputable def c3245 : VerifiedNonhalting4 := ⟨c3245M,
  GhostNGram.check_neverHalts c3245M c3245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3245t_closed)⟩
noncomputable def c3246M : Machine 4 := unpackMachine4 15598715217
noncomputable def c3246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c0103070c1f3c0ff000c0c3033c3ff0
noncomputable def c3246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c3246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3246tll c3246tlr
noncomputable def c3246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fecffbc03f0f80fe3ccbf3230fb0fe
noncomputable def c3246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3f0ffc330ffcff
noncomputable def c3246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c3246trl c3246trr
noncomputable def c3246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3246tl c3246tr
noncomputable def c3246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3246t⟩
theorem c3246tll_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tll.values = true := by
  decide +kernel
theorem c3246tlr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tlr.values = true := by
  decide +kernel
theorem c3246tl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3246tll c3246tlr (by decide +kernel) c3246tll_closed c3246tlr_closed
theorem c3246trl_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246trl.values = true := by
  decide +kernel
theorem c3246trr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246trr.values = true := by
  decide +kernel
theorem c3246tr_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c3246trl c3246trr (by decide +kernel) c3246trl_closed c3246trr_closed
theorem c3246t_closed : every (GhostNGram.checkLocal c3246M c3246S 1) c3246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3246tl c3246tr (by decide +kernel) c3246tl_closed c3246tr_closed
noncomputable def c3246 : VerifiedNonhalting4 := ⟨c3246M,
  GhostNGram.check_neverHalts c3246M c3246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3246t_closed)⟩
noncomputable def c3247M : Machine 4 := unpackMachine4 16878715217
noncomputable def c3247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbc320ccb3323ff7ffdf3f43fdcff7032
noncomputable def c3247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3247tll c3247tlr
noncomputable def c3247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c030f0f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c3247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff3f0ffc330ffcff
noncomputable def c3247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c3247trl c3247trr
noncomputable def c3247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3247tl c3247tr
noncomputable def c3247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3247t⟩
theorem c3247tll_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tll.values = true := by
  decide +kernel
theorem c3247tlr_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tlr.values = true := by
  decide +kernel
theorem c3247tl_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3247tll c3247tlr (by decide +kernel) c3247tll_closed c3247tlr_closed
theorem c3247trl_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247trl.values = true := by
  decide +kernel
theorem c3247trr_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247trr.values = true := by
  decide +kernel
theorem c3247tr_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c3247trl c3247trr (by decide +kernel) c3247trl_closed c3247trr_closed
theorem c3247t_closed : every (GhostNGram.checkLocal c3247M c3247S 1) c3247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3247tl c3247tr (by decide +kernel) c3247tl_closed c3247tr_closed
noncomputable def c3247 : VerifiedNonhalting4 := ⟨c3247M,
  GhostNGram.check_neverHalts c3247M c3247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3247t_closed)⟩
noncomputable def c3248M : Machine 4 := unpackMachine4 18158715217
noncomputable def c3248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7032
noncomputable def c3248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3248tll c3248tlr
noncomputable def c3248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f3fe03fb0fe0ffbc03
noncomputable def c3248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff30ffc3f33fc3ff
noncomputable def c3248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c3248trl c3248trr
noncomputable def c3248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3248tl c3248tr
noncomputable def c3248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3248t⟩
theorem c3248tll_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tll.values = true := by
  decide +kernel
theorem c3248tlr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tlr.values = true := by
  decide +kernel
theorem c3248tl_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3248tll c3248tlr (by decide +kernel) c3248tll_closed c3248tlr_closed
theorem c3248trl_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248trl.values = true := by
  decide +kernel
theorem c3248trr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248trr.values = true := by
  decide +kernel
theorem c3248tr_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c3248trl c3248trr (by decide +kernel) c3248trl_closed c3248trr_closed
theorem c3248t_closed : every (GhostNGram.checkLocal c3248M c3248S 1) c3248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3248tl c3248tr (by decide +kernel) c3248tl_closed c3248tr_closed
noncomputable def c3248 : VerifiedNonhalting4 := ⟨c3248M,
  GhostNGram.check_neverHalts c3248M c3248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3248t_closed)⟩
noncomputable def c3249M : Machine 4 := unpackMachine4 21998715217
noncomputable def c3249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c303f83fe30fc0fd0ff4ff000c0cf00304332
noncomputable def c3249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3249t⟩
theorem c3249t_closed : every (GhostNGram.checkLocal c3249M c3249S 1) c3249t.values = true := by
  decide +kernel
noncomputable def c3249 : VerifiedNonhalting4 := ⟨c3249M,
  GhostNGram.check_neverHalts c3249M c3249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3249t_closed)⟩
noncomputable def c3250M : Machine 4 := unpackMachine4 23278715217
noncomputable def c3250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff83c330fc3fd0cc8ff000c0cf003040fe
noncomputable def c3250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3250t⟩
theorem c3250t_closed : every (GhostNGram.checkLocal c3250M c3250S 1) c3250t.values = true := by
  decide +kernel
noncomputable def c3250 : VerifiedNonhalting4 := ⟨c3250M,
  GhostNGram.check_neverHalts c3250M c3250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3250t_closed)⟩
noncomputable def c3251M : Machine 4 := unpackMachine4 24558715217
noncomputable def c3251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff03f83fd0cc8ff000c0cf003043fe
noncomputable def c3251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3251t⟩
theorem c3251t_closed : every (GhostNGram.checkLocal c3251M c3251S 1) c3251t.values = true := by
  decide +kernel
noncomputable def c3251 : VerifiedNonhalting4 := ⟨c3251M,
  GhostNGram.check_neverHalts c3251M c3251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3251t_closed)⟩
noncomputable def c3252M : Machine 4 := unpackMachine4 251515237
noncomputable def c3252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3ccc0030c0cc000c030f0cc3c3c0cc
noncomputable def c3252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8c3fdc030403fdc0ff7c3fd
noncomputable def c3252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3252tll c3252tlr
noncomputable def c3252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fe3ffcbfff200ff83ff2c3fc8cff2f3fcb3ff2
noncomputable def c3252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc30ff0f3fc33ff0ccfc3f0ff80fc3c3f0fcfc3
noncomputable def c3252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c3252trl c3252trr
noncomputable def c3252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3252tl c3252tr
noncomputable def c3252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3252t⟩
theorem c3252tll_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tll.values = true := by
  decide +kernel
theorem c3252tlr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tlr.values = true := by
  decide +kernel
theorem c3252tl_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3252tll c3252tlr (by decide +kernel) c3252tll_closed c3252tlr_closed
theorem c3252trl_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252trl.values = true := by
  decide +kernel
theorem c3252trr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252trr.values = true := by
  decide +kernel
theorem c3252tr_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c3252trl c3252trr (by decide +kernel) c3252trl_closed c3252trr_closed
theorem c3252t_closed : every (GhostNGram.checkLocal c3252M c3252S 2) c3252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3252tl c3252tr (by decide +kernel) c3252tl_closed c3252tr_closed
noncomputable def c3252 : VerifiedNonhalting4 := ⟨c3252M,
  GhostNGram.check_neverHalts c3252M c3252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3252t_closed)⟩
noncomputable def c3253M : Machine 4 := unpackMachine4 251515277
noncomputable def c3253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c8033200307c0fd00ff4f0ccfc33030f0000c33030fc03033cc
noncomputable def c3253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf0c0fc3f03f803fe3cf0c0ff2f00f8f3f2fc3c833f2fcfc8c0fe
noncomputable def c3253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c3253tl c3253tr
noncomputable def c3253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3253t⟩
theorem c3253tl_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tl.values = true := by
  decide +kernel
theorem c3253tr_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253tr.values = true := by
  decide +kernel
theorem c3253t_closed : every (GhostNGram.checkLocal c3253M c3253S 2) c3253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c3253tl c3253tr (by decide +kernel) c3253tl_closed c3253tr_closed
noncomputable def c3253 : VerifiedNonhalting4 := ⟨c3253M,
  GhostNGram.check_neverHalts c3253M c3253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3253t_closed)⟩
noncomputable def c3254M : Machine 4 := unpackMachine4 251515477
noncomputable def c3254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10ff4cfc00c0cf03fc0ffc
noncomputable def c3254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefffbcfef0f80fe33f83fe
noncomputable def c3254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3254tl c3254tr
noncomputable def c3254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3254t⟩
theorem c3254tl_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tl.values = true := by
  decide +kernel
theorem c3254tr_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254tr.values = true := by
  decide +kernel
theorem c3254t_closed : every (GhostNGram.checkLocal c3254M c3254S 1) c3254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3254tl c3254tr (by decide +kernel) c3254tl_closed c3254tr_closed
noncomputable def c3254 : VerifiedNonhalting4 := ⟨c3254M,
  GhostNGram.check_neverHalts c3254M c3254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3254t_closed)⟩
noncomputable def c3255M : Machine 4 := unpackMachine4 1537915437
noncomputable def c3255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff000f0c3c33c3cf000c0c30f0c0ff0
noncomputable def c3255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ffc03070c10ff33fcc3f0cfcf3f0ffc
noncomputable def c3255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c3255tll c3255tlr
noncomputable def c3255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32cff4ffd33f7cfd0ff7ffd
noncomputable def c3255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfcf0cfc3ff0f0cf
noncomputable def c3255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3255trl c3255trr
noncomputable def c3255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3255tl c3255tr
noncomputable def c3255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3255t⟩
theorem c3255tll_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tll.values = true := by
  decide +kernel
theorem c3255tlr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tlr.values = true := by
  decide +kernel
theorem c3255tl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c3255tll c3255tlr (by decide +kernel) c3255tll_closed c3255tlr_closed
theorem c3255trl_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255trl.values = true := by
  decide +kernel
theorem c3255trr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255trr.values = true := by
  decide +kernel
theorem c3255tr_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3255trl c3255trr (by decide +kernel) c3255trl_closed c3255trr_closed
theorem c3255t_closed : every (GhostNGram.checkLocal c3255M c3255S 1) c3255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3255tl c3255tr (by decide +kernel) c3255tl_closed c3255tr_closed
noncomputable def c3255 : VerifiedNonhalting4 := ⟨c3255M,
  GhostNGram.check_neverHalts c3255M c3255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3255t_closed)⟩
noncomputable def c3256M : Machine 4 := unpackMachine4 4104315217
noncomputable def c3256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd030403d03f4ff000c0c3033c0001
noncomputable def c3256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c3ce0cc800e03380c3
noncomputable def c3256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3256tl c3256tr
noncomputable def c3256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3256t⟩
theorem c3256tl_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tl.values = true := by
  decide +kernel
theorem c3256tr_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256tr.values = true := by
  decide +kernel
theorem c3256t_closed : every (GhostNGram.checkLocal c3256M c3256S 1) c3256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3256tl c3256tr (by decide +kernel) c3256tl_closed c3256tr_closed
noncomputable def c3256 : VerifiedNonhalting4 := ⟨c3256M,
  GhostNGram.check_neverHalts c3256M c3256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3256t_closed)⟩
noncomputable def c3257M : Machine 4 := unpackMachine4 4107515217
noncomputable def c3257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf033833200383ce0ff40c103f4cf000c0c303fc0032
noncomputable def c3257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3257t⟩
theorem c3257t_closed : every (GhostNGram.checkLocal c3257M c3257S 1) c3257t.values = true := by
  decide +kernel
noncomputable def c3257 : VerifiedNonhalting4 := ⟨c3257M,
  GhostNGram.check_neverHalts c3257M c3257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3257t_closed)⟩
noncomputable def c3258M : Machine 4 := unpackMachine4 4110715217
noncomputable def c3258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fd0ff4ff000c0c3033c00c1
noncomputable def c3258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c00300380ce0f383c3
noncomputable def c3258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3258tl c3258tr
noncomputable def c3258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3258t⟩
theorem c3258tl_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tl.values = true := by
  decide +kernel
theorem c3258tr_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258tr.values = true := by
  decide +kernel
theorem c3258t_closed : every (GhostNGram.checkLocal c3258M c3258S 1) c3258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3258tl c3258tr (by decide +kernel) c3258tl_closed c3258tr_closed
noncomputable def c3258 : VerifiedNonhalting4 := ⟨c3258M,
  GhostNGram.check_neverHalts c3258M c3258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3258t_closed)⟩
noncomputable def c3259M : Machine 4 := unpackMachine4 4117115217
noncomputable def c3259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f3830e03383c30cc80c10ff4cf000c03303fc000e
noncomputable def c3259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3259t⟩
theorem c3259t_closed : every (GhostNGram.checkLocal c3259M c3259S 1) c3259t.values = true := by
  decide +kernel
noncomputable def c3259 : VerifiedNonhalting4 := ⟨c3259M,
  GhostNGram.check_neverHalts c3259M c3259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3259t_closed)⟩
noncomputable def c3260M : Machine 4 := unpackMachine4 4120315217
noncomputable def c3260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00043010304cf000c0c303cc0ff0
noncomputable def c3260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f383c3033c30e00c833200380ce
noncomputable def c3260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3260tl c3260tr
noncomputable def c3260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3260t⟩
theorem c3260tl_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tl.values = true := by
  decide +kernel
theorem c3260tr_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260tr.values = true := by
  decide +kernel
theorem c3260t_closed : every (GhostNGram.checkLocal c3260M c3260S 1) c3260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3260tl c3260tr (by decide +kernel) c3260tl_closed c3260tr_closed
noncomputable def c3260 : VerifiedNonhalting4 := ⟨c3260M,
  GhostNGram.check_neverHalts c3260M c3260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3260t_closed)⟩
noncomputable def c3261M : Machine 4 := unpackMachine4 4123515217
noncomputable def c3261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf033833200383ce0ff40c103f4cf000c0c303fc0032
noncomputable def c3261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3261t⟩
theorem c3261t_closed : every (GhostNGram.checkLocal c3261M c3261S 1) c3261t.values = true := by
  decide +kernel
noncomputable def c3261 : VerifiedNonhalting4 := ⟨c3261M,
  GhostNGram.check_neverHalts c3261M c3261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3261t_closed)⟩
noncomputable def c3262M : Machine 4 := unpackMachine4 4126715217
noncomputable def c3262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203f43fd00c8ff000c0c3033c00c1
noncomputable def c3262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0f0c00f033c30303383ce000c0c3
noncomputable def c3262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3262tl c3262tr
noncomputable def c3262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3262t⟩
theorem c3262tl_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tl.values = true := by
  decide +kernel
theorem c3262tr_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262tr.values = true := by
  decide +kernel
theorem c3262t_closed : every (GhostNGram.checkLocal c3262M c3262S 1) c3262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3262tl c3262tr (by decide +kernel) c3262tl_closed c3262tr_closed
noncomputable def c3262 : VerifiedNonhalting4 := ⟨c3262M,
  GhostNGram.check_neverHalts c3262M c3262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3262t_closed)⟩
noncomputable def c3263M : Machine 4 := unpackMachine4 4136315217
noncomputable def c3263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033c0fe0cc803e0ff83fd30f4cfd300403033c0ff00304ffd
noncomputable def c3263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3263t⟩
theorem c3263t_closed : every (GhostNGram.checkLocal c3263M c3263S 1) c3263t.values = true := by
  decide +kernel
noncomputable def c3263 : VerifiedNonhalting4 := ⟨c3263M,
  GhostNGram.check_neverHalts c3263M c3263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3263t_closed)⟩
noncomputable def c3264M : Machine 4 := unpackMachine4 4139515217
noncomputable def c3264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf3c0ff000c3c3033c3ff0
noncomputable def c3264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8c32cff4ffdfff7c32
noncomputable def c3264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3264tll c3264tlr
noncomputable def c3264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff83fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c3264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfcf0cfc3ff0f0cf
noncomputable def c3264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c3264trl c3264trr
noncomputable def c3264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3264tl c3264tr
noncomputable def c3264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3264t⟩
theorem c3264tll_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tll.values = true := by
  decide +kernel
theorem c3264tlr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tlr.values = true := by
  decide +kernel
theorem c3264tl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3264tll c3264tlr (by decide +kernel) c3264tll_closed c3264tlr_closed
theorem c3264trl_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264trl.values = true := by
  decide +kernel
theorem c3264trr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264trr.values = true := by
  decide +kernel
theorem c3264tr_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c3264trl c3264trr (by decide +kernel) c3264trl_closed c3264trr_closed
theorem c3264t_closed : every (GhostNGram.checkLocal c3264M c3264S 1) c3264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3264tl c3264tr (by decide +kernel) c3264tl_closed c3264tr_closed
noncomputable def c3264 : VerifiedNonhalting4 := ⟨c3264M,
  GhostNGram.check_neverHalts c3264M c3264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3264t_closed)⟩
noncomputable def c3265M : Machine 4 := unpackMachine4 4142715217
noncomputable def c3265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3323ccb0320ff73fd3ff4332
noncomputable def c3265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3265tll c3265tlr
noncomputable def c3265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003300f3fe03fb0fe0ff8003
noncomputable def c3265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cf3f0cc0f033cccf
noncomputable def c3265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c3265trl c3265trr
noncomputable def c3265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c3265tl c3265tr
noncomputable def c3265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3265t⟩
theorem c3265tll_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tll.values = true := by
  decide +kernel
theorem c3265tlr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tlr.values = true := by
  decide +kernel
theorem c3265tl_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3265tll c3265tlr (by decide +kernel) c3265tll_closed c3265tlr_closed
theorem c3265trl_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265trl.values = true := by
  decide +kernel
theorem c3265trr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265trr.values = true := by
  decide +kernel
theorem c3265tr_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c3265trl c3265trr (by decide +kernel) c3265trl_closed c3265trr_closed
theorem c3265t_closed : every (GhostNGram.checkLocal c3265M c3265S 1) c3265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c3265tl c3265tr (by decide +kernel) c3265tl_closed c3265tr_closed
noncomputable def c3265 : VerifiedNonhalting4 := ⟨c3265M,
  GhostNGram.check_neverHalts c3265M c3265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3265t_closed)⟩
noncomputable def c3266M : Machine 4 := unpackMachine4 4149115217
noncomputable def c3266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf03f833200f83fe0f04ff00304cf000c00f00fc03fd
noncomputable def c3266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3266t⟩
theorem c3266t_closed : every (GhostNGram.checkLocal c3266M c3266S 1) c3266t.values = true := by
  decide +kernel
noncomputable def c3266 : VerifiedNonhalting4 := ⟨c3266M,
  GhostNGram.check_neverHalts c3266M c3266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3266t_closed)⟩
noncomputable def c3267M : Machine 4 := unpackMachine4 4152315217
noncomputable def c3267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3fe00f80fe0f0c3c10ff4ff000c0cf00304332
noncomputable def c3267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3267t⟩
theorem c3267t_closed : every (GhostNGram.checkLocal c3267M c3267S 1) c3267t.values = true := by
  decide +kernel
noncomputable def c3267 : VerifiedNonhalting4 := ⟨c3267M,
  GhostNGram.check_neverHalts c3267M c3267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3267t_closed)⟩
noncomputable def c3268M : Machine 4 := unpackMachine4 4158715217
noncomputable def c3268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80fd0ff4ff000c0c3033c00c1
noncomputable def c3268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c300f80fe0ff83c3
noncomputable def c3268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3268tl c3268tr
noncomputable def c3268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3268t⟩
theorem c3268tl_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tl.values = true := by
  decide +kernel
theorem c3268tr_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268tr.values = true := by
  decide +kernel
theorem c3268t_closed : every (GhostNGram.checkLocal c3268M c3268S 1) c3268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3268tl c3268tr (by decide +kernel) c3268tl_closed c3268tr_closed
noncomputable def c3268 : VerifiedNonhalting4 := ⟨c3268M,
  GhostNGram.check_neverHalts c3268M c3268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3268t_closed)⟩
noncomputable def c3269M : Machine 4 := unpackMachine4 14337915237
noncomputable def c3269tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ccc0030c00c3033330f0000c300300c3c0f0f0
noncomputable def c3269tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff403fdc0ff700c10cf3333cc00304c0c1
noncomputable def c3269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c3269tll c3269tlr
noncomputable def c3269trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0f333203f0cc332ccff40332c0cc83332
noncomputable def c3269trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ff0ff0f3fc300ffcc3ff
noncomputable def c3269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c3269trl c3269trr
noncomputable def c3269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3269tl c3269tr
noncomputable def c3269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c3269t⟩
theorem c3269tll_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tll.values = true := by
  decide +kernel
theorem c3269tlr_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tlr.values = true := by
  decide +kernel
theorem c3269tl_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c3269tll c3269tlr (by decide +kernel) c3269tll_closed c3269tlr_closed
theorem c3269trl_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269trl.values = true := by
  decide +kernel
theorem c3269trr_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269trr.values = true := by
  decide +kernel
theorem c3269tr_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c3269trl c3269trr (by decide +kernel) c3269trl_closed c3269trr_closed
theorem c3269t_closed : every (GhostNGram.checkLocal c3269M c3269S 2) c3269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3269tl c3269tr (by decide +kernel) c3269tl_closed c3269tr_closed
noncomputable def c3269 : VerifiedNonhalting4 := ⟨c3269M,
  GhostNGram.check_neverHalts c3269M c3269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3269t_closed)⟩
noncomputable def c3270M : Machine 4 := unpackMachine4 15617915217
noncomputable def c3270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43320f0cc3d33f4ff000c0cf003043fd
noncomputable def c3270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3270t⟩
theorem c3270t_closed : every (GhostNGram.checkLocal c3270M c3270S 1) c3270t.values = true := by
  decide +kernel
noncomputable def c3270 : VerifiedNonhalting4 := ⟨c3270M,
  GhostNGram.check_neverHalts c3270M c3270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3270t_closed)⟩
noncomputable def c3271M : Machine 4 := unpackMachine4 16904315217
noncomputable def c3271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fdc3f70c1c0f4cfdc004ff0ffc0cf000c3c30f3c00c1
noncomputable def c3271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff3c33f0c0ff330ccce3f38f320ccb33230383c3
noncomputable def c3271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c3271tl c3271tr
noncomputable def c3271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3271t⟩
theorem c3271tl_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tl.values = true := by
  decide +kernel
theorem c3271tr_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271tr.values = true := by
  decide +kernel
theorem c3271t_closed : every (GhostNGram.checkLocal c3271M c3271S 1) c3271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c3271tl c3271tr (by decide +kernel) c3271tl_closed c3271tr_closed
noncomputable def c3271 : VerifiedNonhalting4 := ⟨c3271M,
  GhostNGram.check_neverHalts c3271M c3271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3271t_closed)⟩
noncomputable def c3272M : Machine 4 := unpackMachine4 16907515217
noncomputable def c3272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307ff00307cf000c0c3033c0ff0
noncomputable def c3272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320cc8ffdc3f43fdcff4032
noncomputable def c3272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3272tll c3272tlr
noncomputable def c3272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc30f0f3c303ff3ce33383ce033800ec038c0ec338fce
noncomputable def c3272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3272tl c3272tr
noncomputable def c3272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3272t⟩
theorem c3272tll_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tll.values = true := by
  decide +kernel
theorem c3272tlr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tlr.values = true := by
  decide +kernel
theorem c3272tl_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3272tll c3272tlr (by decide +kernel) c3272tll_closed c3272tlr_closed
theorem c3272tr_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272tr.values = true := by
  decide +kernel
theorem c3272t_closed : every (GhostNGram.checkLocal c3272M c3272S 1) c3272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3272tl c3272tr (by decide +kernel) c3272tl_closed c3272tr_closed
noncomputable def c3272 : VerifiedNonhalting4 := ⟨c3272M,
  GhostNGram.check_neverHalts c3272M c3272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3272t_closed)⟩
noncomputable def c3273M : Machine 4 := unpackMachine4 16910715217
noncomputable def c3273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c8332cff4cfd0ff4ffd0304ff0ffc0cf000c3c30f3c30c1
noncomputable def c3273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcfc3c0ff0ff0f0c003c00ccce3cc8c0e3f3b3c3
noncomputable def c3273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c3273tl c3273tr
noncomputable def c3273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3273t⟩
theorem c3273tl_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tl.values = true := by
  decide +kernel
theorem c3273tr_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273tr.values = true := by
  decide +kernel
theorem c3273t_closed : every (GhostNGram.checkLocal c3273M c3273S 1) c3273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c3273tl c3273tr (by decide +kernel) c3273tl_closed c3273tr_closed
noncomputable def c3273 : VerifiedNonhalting4 := ⟨c3273M,
  GhostNGram.check_neverHalts c3273M c3273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3273t_closed)⟩
noncomputable def c3274M : Machine 4 := unpackMachine4 16923515217
noncomputable def c3274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203040fd0ff4cf000c0c303cc0ff0
noncomputable def c3274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f383c303fcf0e0038c0e0c38cce
noncomputable def c3274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3274tl c3274tr
noncomputable def c3274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3274t⟩
theorem c3274tl_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tl.values = true := by
  decide +kernel
theorem c3274tr_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274tr.values = true := by
  decide +kernel
theorem c3274t_closed : every (GhostNGram.checkLocal c3274M c3274S 1) c3274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3274tl c3274tr (by decide +kernel) c3274tl_closed c3274tr_closed
noncomputable def c3274 : VerifiedNonhalting4 := ⟨c3274M,
  GhostNGram.check_neverHalts c3274M c3274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3274t_closed)⟩
noncomputable def c3275M : Machine 4 := unpackMachine4 16936315217
noncomputable def c3275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33230fbcfd0ff7ffdf0040c100c0cf03fc3c3d
noncomputable def c3275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83c333fbcfe3ff80ff
noncomputable def c3275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3275tl c3275tr
noncomputable def c3275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3275t⟩
theorem c3275tl_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275tl.values = true := by
  decide +kernel
theorem c3275tr_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275tr.values = true := by
  decide +kernel
theorem c3275t_closed : every (GhostNGram.checkLocal c3275M c3275S 1) c3275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3275tl c3275tr (by decide +kernel) c3275tl_closed c3275tr_closed
noncomputable def c3275 : VerifiedNonhalting4 := ⟨c3275M,
  GhostNGram.check_neverHalts c3275M c3275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3275t_closed)⟩
noncomputable def c3276M : Machine 4 := unpackMachine4 16939515217
noncomputable def c3276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcfd0ff7c323fc00c100c3c3033c0cfd
noncomputable def c3276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff0ffcfff3ffbffef0f8cfef3f83c3
noncomputable def c3276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3276tl c3276tr
noncomputable def c3276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3276t⟩
theorem c3276tl_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tl.values = true := by
  decide +kernel
theorem c3276tr_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276tr.values = true := by
  decide +kernel
theorem c3276t_closed : every (GhostNGram.checkLocal c3276M c3276S 1) c3276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3276tl c3276tr (by decide +kernel) c3276tl_closed c3276tr_closed
noncomputable def c3276 : VerifiedNonhalting4 := ⟨c3276M,
  GhostNGram.check_neverHalts c3276M c3276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3276t_closed)⟩
noncomputable def c3277M : Machine 4 := unpackMachine4 16942715217
noncomputable def c3277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1c304cfdf3c0ff000c3c3033c3ff0
noncomputable def c3277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eccc8f32fccbc32cff4ffdfff4332
noncomputable def c3277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3277tll c3277tlr
noncomputable def c3277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00fc030f0fffe33fbcfe3ff8003
noncomputable def c3277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff0ffff0fc3f03ffcff
noncomputable def c3277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c3277trl c3277trr
noncomputable def c3277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3277tl c3277tr
noncomputable def c3277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3277t⟩
theorem c3277tll_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tll.values = true := by
  decide +kernel
theorem c3277tlr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tlr.values = true := by
  decide +kernel
theorem c3277tl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3277tll c3277tlr (by decide +kernel) c3277tll_closed c3277tlr_closed
theorem c3277trl_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277trl.values = true := by
  decide +kernel
theorem c3277trr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277trr.values = true := by
  decide +kernel
theorem c3277tr_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c3277trl c3277trr (by decide +kernel) c3277trl_closed c3277trr_closed
theorem c3277t_closed : every (GhostNGram.checkLocal c3277M c3277S 1) c3277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3277tl c3277tr (by decide +kernel) c3277tl_closed c3277tr_closed
noncomputable def c3277 : VerifiedNonhalting4 := ⟨c3277M,
  GhostNGram.check_neverHalts c3277M c3277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3277t_closed)⟩
noncomputable def c3278M : Machine 4 := unpackMachine4 16952315217
noncomputable def c3278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0f0c0fd0ff4ff000c0cf00304332
noncomputable def c3278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3278t⟩
theorem c3278t_closed : every (GhostNGram.checkLocal c3278M c3278S 1) c3278t.values = true := by
  decide +kernel
noncomputable def c3278 : VerifiedNonhalting4 := ⟨c3278M,
  GhostNGram.check_neverHalts c3278M c3278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3278t_closed)⟩
noncomputable def c3279M : Machine 4 := unpackMachine4 16958715217
noncomputable def c3279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f8ffe0f0c3fd0cc8ff000c0cf00304c3e
noncomputable def c3279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3279t⟩
theorem c3279t_closed : every (GhostNGram.checkLocal c3279M c3279S 1) c3279t.values = true := by
  decide +kernel
noncomputable def c3279 : VerifiedNonhalting4 := ⟨c3279M,
  GhostNGram.check_neverHalts c3279M c3279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3279t_closed)⟩
noncomputable def c3280M : Machine 4 := unpackMachine4 23297915237
noncomputable def c3280tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3ccc0030c0cc000c030f0cc3c3c0cc
noncomputable def c3280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33200ccb033230cc8c3fdc030403fdc0ff7c3fd
noncomputable def c3280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3280tll c3280tlr
noncomputable def c3280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fc33ffcbfff203f0c3ff2c3fc8cff2f3fcb3ff2
noncomputable def c3280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ff00fff03ff30ffcffc3f3f0c3fc3cff0fffc3
noncomputable def c3280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c3280trl c3280trr
noncomputable def c3280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3280tl c3280tr
noncomputable def c3280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3280t⟩
theorem c3280tll_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tll.values = true := by
  decide +kernel
theorem c3280tlr_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tlr.values = true := by
  decide +kernel
theorem c3280tl_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3280tll c3280tlr (by decide +kernel) c3280tll_closed c3280tlr_closed
theorem c3280trl_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280trl.values = true := by
  decide +kernel
theorem c3280trr_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280trr.values = true := by
  decide +kernel
theorem c3280tr_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c3280trl c3280trr (by decide +kernel) c3280trl_closed c3280trr_closed
theorem c3280t_closed : every (GhostNGram.checkLocal c3280M c3280S 2) c3280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3280tl c3280tr (by decide +kernel) c3280tl_closed c3280tr_closed
noncomputable def c3280 : VerifiedNonhalting4 := ⟨c3280M,
  GhostNGram.check_neverHalts c3280M c3280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3280t_closed)⟩
noncomputable def c3281M : Machine 4 := unpackMachine4 705915237
noncomputable def c3281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff703fd00304f3ccfcf3300c10cf30c0ccf033330f0000c030f0c003333cc
noncomputable def c3281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcfc33203fcf0332f0ff4033230ccb0ff3
noncomputable def c3281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3281tl c3281tr
noncomputable def c3281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3281t⟩
theorem c3281tl_closed : every (GhostNGram.checkLocal c3281M c3281S 2) c3281tl.values = true := by
  decide +kernel
theorem c3281tr_closed : every (GhostNGram.checkLocal c3281M c3281S 2) c3281tr.values = true := by
  decide +kernel
theorem c3281t_closed : every (GhostNGram.checkLocal c3281M c3281S 2) c3281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3281tl c3281tr (by decide +kernel) c3281tl_closed c3281tr_closed
noncomputable def c3281 : VerifiedNonhalting4 := ⟨c3281M,
  GhostNGram.check_neverHalts c3281M c3281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3281t_closed)⟩
noncomputable def c3282M : Machine 4 := unpackMachine4 8385915257
noncomputable def c3282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c30ff0ffc3c0cfcc0cf000c3c300cc3cf0
noncomputable def c3282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c1ff330013333ccc3f33301
noncomputable def c3282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c3282tll c3282tlr
noncomputable def c3282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ffdfff4c32f3f43fdccf70fd33f73fd
noncomputable def c3282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fff30f3cfcff3cc3f33ccbf3233ccff3
noncomputable def c3282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3282trl c3282trr
noncomputable def c3282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3282tl c3282tr
noncomputable def c3282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3282t⟩
theorem c3282tll_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tll.values = true := by
  decide +kernel
theorem c3282tlr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tlr.values = true := by
  decide +kernel
theorem c3282tl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c3282tll c3282tlr (by decide +kernel) c3282tll_closed c3282tlr_closed
theorem c3282trl_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282trl.values = true := by
  decide +kernel
theorem c3282trr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282trr.values = true := by
  decide +kernel
theorem c3282tr_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3282trl c3282trr (by decide +kernel) c3282trl_closed c3282trr_closed
theorem c3282t_closed : every (GhostNGram.checkLocal c3282M c3282S 1) c3282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3282tl c3282tr (by decide +kernel) c3282tl_closed c3282tr_closed
noncomputable def c3282 : VerifiedNonhalting4 := ⟨c3282M,
  GhostNGram.check_neverHalts c3282M c3282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3282t_closed)⟩
noncomputable def c3283M : Machine 4 := unpackMachine4 9665915257
noncomputable def c3283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c3fc3ff0f033f3033c3c3000c0c303cc3cf0
noncomputable def c3283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d3cf703dc3073c10cf4301cc07fccf330fccc0040c1
noncomputable def c3283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3283tll c3283tlr
noncomputable def c3283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3323cc8c32fff4032f0c83fdcff4cfd03f70fdf3f4ffd
noncomputable def c3283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cff3ffcfcf303cccf30fcc0cf
noncomputable def c3283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3283trl c3283trr
noncomputable def c3283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3283tl c3283tr
noncomputable def c3283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3283t⟩
theorem c3283tll_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tll.values = true := by
  decide +kernel
theorem c3283tlr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tlr.values = true := by
  decide +kernel
theorem c3283tl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3283tll c3283tlr (by decide +kernel) c3283tll_closed c3283tlr_closed
theorem c3283trl_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283trl.values = true := by
  decide +kernel
theorem c3283trr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283trr.values = true := by
  decide +kernel
theorem c3283tr_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3283trl c3283trr (by decide +kernel) c3283trl_closed c3283trr_closed
theorem c3283t_closed : every (GhostNGram.checkLocal c3283M c3283S 1) c3283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3283tl c3283tr (by decide +kernel) c3283tl_closed c3283tr_closed
noncomputable def c3283 : VerifiedNonhalting4 := ⟨c3283M,
  GhostNGram.check_neverHalts c3283M c3283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3283t_closed)⟩
noncomputable def c3284M : Machine 4 := unpackMachine4 21185915257
noncomputable def c3284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f43c1c0f70013f33fcc0307cccf030ccc0fc0030f0c0cf03fc03cc
noncomputable def c3284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3fcfcf30fcfff30cc8c32f0c83fd33f7cfdcff4cf3
noncomputable def c3284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3284tl c3284tr
noncomputable def c3284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3284t⟩
theorem c3284tl_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tl.values = true := by
  decide +kernel
theorem c3284tr_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284tr.values = true := by
  decide +kernel
theorem c3284t_closed : every (GhostNGram.checkLocal c3284M c3284S 1) c3284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3284tl c3284tr (by decide +kernel) c3284tl_closed c3284tr_closed
noncomputable def c3284 : VerifiedNonhalting4 := ⟨c3284M,
  GhostNGram.check_neverHalts c3284M c3284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3284t_closed)⟩
noncomputable def c3285M : Machine 4 := unpackMachine4 22465915257
noncomputable def c3285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdc0f70fd0307fccc0043c1f333c0c3330cf000c3c303fc0fcc
noncomputable def c3285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3fcfcf30fcfff30cc8c32f0c8ffd0ff73fdfff4cf3
noncomputable def c3285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3285tl c3285tr
noncomputable def c3285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3285t⟩
theorem c3285tl_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tl.values = true := by
  decide +kernel
theorem c3285tr_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285tr.values = true := by
  decide +kernel
theorem c3285t_closed : every (GhostNGram.checkLocal c3285M c3285S 1) c3285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3285tl c3285tr (by decide +kernel) c3285tl_closed c3285tr_closed
noncomputable def c3285 : VerifiedNonhalting4 := ⟨c3285M,
  GhostNGram.check_neverHalts c3285M c3285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3285t_closed)⟩
noncomputable def c3286M : Machine 4 := unpackMachine4 712315277
noncomputable def c3286tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f7c0fdc000400c1c00f4f0ccfc33030f0000c33030cc03033cc
noncomputable def c3286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcc0ff30cfcf33f33cfccc0ce303cc0332300cbc032f003bc0f3
noncomputable def c3286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3286tl c3286tr
noncomputable def c3286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3286t⟩
theorem c3286tl_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tl.values = true := by
  decide +kernel
theorem c3286tr_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286tr.values = true := by
  decide +kernel
theorem c3286t_closed : every (GhostNGram.checkLocal c3286M c3286S 2) c3286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3286tl c3286tr (by decide +kernel) c3286tl_closed c3286tr_closed
noncomputable def c3286 : VerifiedNonhalting4 := ⟨c3286M,
  GhostNGram.check_neverHalts c3286M c3286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3286t_closed)⟩
noncomputable def c3287M : Machine 4 := unpackMachine4 715515277
noncomputable def c3287tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3033ccccf30f3cccc3c030cc000c030300c3c330cc
noncomputable def c3287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003230ff7c3fd000c803fdc030400fdc03f703fd
noncomputable def c3287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3287tll c3287tlr
noncomputable def c3287trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f33033bc0ce00fcf000ec0cc8c332f0cc8c00e
noncomputable def c3287trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f0fcc0ff3c3fcfcff3
noncomputable def c3287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c3287trl c3287trr
noncomputable def c3287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3287tl c3287tr
noncomputable def c3287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3287t⟩
theorem c3287tll_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tll.values = true := by
  decide +kernel
theorem c3287tlr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tlr.values = true := by
  decide +kernel
theorem c3287tl_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3287tll c3287tlr (by decide +kernel) c3287tll_closed c3287tlr_closed
theorem c3287trl_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287trl.values = true := by
  decide +kernel
theorem c3287trr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287trr.values = true := by
  decide +kernel
theorem c3287tr_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c3287trl c3287trr (by decide +kernel) c3287trl_closed c3287trr_closed
theorem c3287t_closed : every (GhostNGram.checkLocal c3287M c3287S 2) c3287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3287tl c3287tr (by decide +kernel) c3287tl_closed c3287tr_closed
noncomputable def c3287 : VerifiedNonhalting4 := ⟨c3287M,
  GhostNGram.check_neverHalts c3287M c3287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3287t_closed)⟩
noncomputable def c3288M : Machine 4 := unpackMachine4 725115277
noncomputable def c3288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0cecf3b00e0ff4332cc380c13330fcc33c003030c0f303fc00fd
noncomputable def c3288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3288t⟩
theorem c3288t_closed : every (GhostNGram.checkLocal c3288M c3288S 1) c3288t.values = true := by
  decide +kernel
noncomputable def c3288 : VerifiedNonhalting4 := ⟨c3288M,
  GhostNGram.check_neverHalts c3288M c3288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3288t_closed)⟩
noncomputable def c3289M : Machine 4 := unpackMachine4 728315277
noncomputable def c3289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04fcc0004c0133c0ff000c0c303cc0ccc
noncomputable def c3289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf30ec33b3ce0cc800e03f43fd00cb00e
noncomputable def c3289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3289tl c3289tr
noncomputable def c3289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3289t⟩
theorem c3289tl_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tl.values = true := by
  decide +kernel
theorem c3289tr_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289tr.values = true := by
  decide +kernel
theorem c3289t_closed : every (GhostNGram.checkLocal c3289M c3289S 1) c3289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3289tl c3289tr (by decide +kernel) c3289tl_closed c3289tr_closed
noncomputable def c3289 : VerifiedNonhalting4 := ⟨c3289M,
  GhostNGram.check_neverHalts c3289M c3289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3289t_closed)⟩
noncomputable def c3290M : Machine 4 := unpackMachine4 741115277
noncomputable def c3290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f433cc00304c0fdcc030f0cc000c330300c3c3f0cc
noncomputable def c3290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3ccfccf3f3fcfccc0fe300c80332f00f833f3
noncomputable def c3290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c3290tl c3290tr
noncomputable def c3290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c3290t⟩
theorem c3290tl_closed : every (GhostNGram.checkLocal c3290M c3290S 2) c3290tl.values = true := by
  decide +kernel
theorem c3290tr_closed : every (GhostNGram.checkLocal c3290M c3290S 2) c3290tr.values = true := by
  decide +kernel
theorem c3290t_closed : every (GhostNGram.checkLocal c3290M c3290S 2) c3290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c3290tl c3290tr (by decide +kernel) c3290tl_closed c3290tr_closed
noncomputable def c3290 : VerifiedNonhalting4 := ⟨c3290M,
  GhostNGram.check_neverHalts c3290M c3290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3290t_closed)⟩
noncomputable def c3291M : Machine 4 := unpackMachine4 757115277
noncomputable def c3291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f30ccb03ec3f8fcc0304ff000c0cf033303fd
noncomputable def c3291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3291t⟩
theorem c3291t_closed : every (GhostNGram.checkLocal c3291M c3291S 1) c3291t.values = true := by
  decide +kernel
noncomputable def c3291 : VerifiedNonhalting4 := ⟨c3291M,
  GhostNGram.check_neverHalts c3291M c3291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3291t_closed)⟩
noncomputable def c3292M : Machine 4 := unpackMachine4 760315277
noncomputable def c3292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0fecff833e0ccb03eccf8fc10304cc1333003033c0ff03f303fd
noncomputable def c3292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3292t⟩
theorem c3292t_closed : every (GhostNGram.checkLocal c3292M c3292S 1) c3292t.values = true := by
  decide +kernel
noncomputable def c3292 : VerifiedNonhalting4 := ⟨c3292M,
  GhostNGram.check_neverHalts c3292M c3292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3292t_closed)⟩
noncomputable def c3293M : Machine 4 := unpackMachine4 763515277
noncomputable def c3293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff433cc00307c0fdfc030f0cc000c330300c3c3f0cc
noncomputable def c3293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3303f8f3f3fcfcc33f200cc8f0f2fc3cbc03e
noncomputable def c3293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3293tl c3293tr
noncomputable def c3293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3293t⟩
theorem c3293tl_closed : every (GhostNGram.checkLocal c3293M c3293S 2) c3293tl.values = true := by
  decide +kernel
theorem c3293tr_closed : every (GhostNGram.checkLocal c3293M c3293S 2) c3293tr.values = true := by
  decide +kernel
theorem c3293t_closed : every (GhostNGram.checkLocal c3293M c3293S 2) c3293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3293tl c3293tr (by decide +kernel) c3293tl_closed c3293tr_closed
noncomputable def c3293 : VerifiedNonhalting4 := ⟨c3293M,
  GhostNGram.check_neverHalts c3293M c3293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3293t_closed)⟩
noncomputable def c3294M : Machine 4 := unpackMachine4 766715277
noncomputable def c3294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff433cc00307c0fdfc030f0cc000c330300c3c3f0cc
noncomputable def c3294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cfccf3f3fcfccf0f300ccbc03e303fbf0f3
noncomputable def c3294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c3294tl c3294tr
noncomputable def c3294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3294t⟩
theorem c3294tl_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294tl.values = true := by
  decide +kernel
theorem c3294tr_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294tr.values = true := by
  decide +kernel
theorem c3294t_closed : every (GhostNGram.checkLocal c3294M c3294S 2) c3294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c3294tl c3294tr (by decide +kernel) c3294tl_closed c3294tr_closed
noncomputable def c3294 : VerifiedNonhalting4 := ⟨c3294M,
  GhostNGram.check_neverHalts c3294M c3294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3294t_closed)⟩
noncomputable def c3295M : Machine 4 := unpackMachine4 1985915297
noncomputable def c3295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333000c03330ccf3c0ff000c0c3033c3ff0
noncomputable def c3295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3040fdc3f7fcc0f333cc3f300c1
noncomputable def c3295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3295tll c3295tlr
noncomputable def c3295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3fcc80330fcf3323ff7ffd0cc8f32
noncomputable def c3295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfffcc00fc03f0cf
noncomputable def c3295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3295trl c3295trr
noncomputable def c3295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3295tl c3295tr
noncomputable def c3295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3295t⟩
theorem c3295tll_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tll.values = true := by
  decide +kernel
theorem c3295tlr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tlr.values = true := by
  decide +kernel
theorem c3295tl_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3295tll c3295tlr (by decide +kernel) c3295tll_closed c3295tlr_closed
theorem c3295trl_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295trl.values = true := by
  decide +kernel
theorem c3295trr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295trr.values = true := by
  decide +kernel
theorem c3295tr_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3295trl c3295trr (by decide +kernel) c3295trl_closed c3295trr_closed
theorem c3295t_closed : every (GhostNGram.checkLocal c3295M c3295S 1) c3295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3295tl c3295tr (by decide +kernel) c3295tl_closed c3295tr_closed
noncomputable def c3295 : VerifiedNonhalting4 := ⟨c3295M,
  GhostNGram.check_neverHalts c3295M c3295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3295t_closed)⟩
noncomputable def c3296M : Machine 4 := unpackMachine4 8385915297
noncomputable def c3296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f30ff4332c03c0c13330fcc33c003030c0f303fc00fd
noncomputable def c3296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3296t⟩
theorem c3296t_closed : every (GhostNGram.checkLocal c3296M c3296S 1) c3296t.values = true := by
  decide +kernel
noncomputable def c3296 : VerifiedNonhalting4 := ⟨c3296M,
  GhostNGram.check_neverHalts c3296M c3296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3296t_closed)⟩
noncomputable def c3297M : Machine 4 := unpackMachine4 10945915297
noncomputable def c3297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc3f300c1f3c0ff000c3c3033c3ff0
noncomputable def c3297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f0cf0f3cf323ff4c320cc83f3
noncomputable def c3297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3297tl c3297tr
noncomputable def c3297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3297t⟩
theorem c3297tl_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tl.values = true := by
  decide +kernel
theorem c3297tr_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297tr.values = true := by
  decide +kernel
theorem c3297t_closed : every (GhostNGram.checkLocal c3297M c3297S 1) c3297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3297tl c3297tr (by decide +kernel) c3297tl_closed c3297tr_closed
noncomputable def c3297 : VerifiedNonhalting4 := ⟨c3297M,
  GhostNGram.check_neverHalts c3297M c3297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3297t_closed)⟩
noncomputable def c3298M : Machine 4 := unpackMachine4 16065915297
noncomputable def c3298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff00ff4033203fcc00c1000c030f00cf33303d
noncomputable def c3298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3298t⟩
theorem c3298t_closed : every (GhostNGram.checkLocal c3298M c3298S 2) c3298t.values = true := by
  decide +kernel
noncomputable def c3298 : VerifiedNonhalting4 := ⟨c3298M,
  GhostNGram.check_neverHalts c3298M c3298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3298t_closed)⟩
noncomputable def c3299M : Machine 4 := unpackMachine4 21185915297
noncomputable def c3299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0cc83f3c0fcfcc0304ff000c0cf033303fd
noncomputable def c3299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3299t⟩
theorem c3299t_closed : every (GhostNGram.checkLocal c3299M c3299S 1) c3299t.values = true := by
  decide +kernel
noncomputable def c3299 : VerifiedNonhalting4 := ⟨c3299M,
  GhostNGram.check_neverHalts c3299M c3299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3299t_closed)⟩
noncomputable def c3300M : Machine 4 := unpackMachine4 23745915297
noncomputable def c3300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff433cc00307c0fdfc030f0cc000c330300c3c3f0cc
noncomputable def c3300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fffcfcc0ff3f00ffc0333c3cbf0f20cfc8f3f3
noncomputable def c3300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c3300tl c3300tr
noncomputable def c3300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3300t⟩
theorem c3300tl_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tl.values = true := by
  decide +kernel
theorem c3300tr_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300tr.values = true := by
  decide +kernel
theorem c3300t_closed : every (GhostNGram.checkLocal c3300M c3300S 2) c3300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c3300tl c3300tr (by decide +kernel) c3300tl_closed c3300tr_closed
noncomputable def c3300 : VerifiedNonhalting4 := ⟨c3300M,
  GhostNGram.check_neverHalts c3300M c3300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3300t_closed)⟩
noncomputable def c3301M : Machine 4 := unpackMachine4 8385915437
noncomputable def c3301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43320f3fcfd0ff40c13ff3ffc33f4ffd
noncomputable def c3301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3301tl c3301tr
noncomputable def c3301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3301t⟩
theorem c3301tl_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tl.values = true := by
  decide +kernel
theorem c3301tr_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301tr.values = true := by
  decide +kernel
theorem c3301t_closed : every (GhostNGram.checkLocal c3301M c3301S 1) c3301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3301tl c3301tr (by decide +kernel) c3301tl_closed c3301tr_closed
noncomputable def c3301 : VerifiedNonhalting4 := ⟨c3301M,
  GhostNGram.check_neverHalts c3301M c3301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3301t_closed)⟩
noncomputable def c3302M : Machine 4 := unpackMachine4 9665915437
noncomputable def c3302tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c3302tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13ff3ffc0c04cfcf0f0f3cfcf3cfc
noncomputable def c3302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3302tll c3302tlr
noncomputable def c3302trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320ff4ffdfff4cfd3cf7f3d03f7cfd
noncomputable def c3302trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf03cc3f3033fccf
noncomputable def c3302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3302trl c3302trr
noncomputable def c3302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3302tl c3302tr
noncomputable def c3302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3302t⟩
theorem c3302tll_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tll.values = true := by
  decide +kernel
theorem c3302tlr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tlr.values = true := by
  decide +kernel
theorem c3302tl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3302tll c3302tlr (by decide +kernel) c3302tll_closed c3302tlr_closed
theorem c3302trl_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302trl.values = true := by
  decide +kernel
theorem c3302trr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302trr.values = true := by
  decide +kernel
theorem c3302tr_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3302trl c3302trr (by decide +kernel) c3302trl_closed c3302trr_closed
theorem c3302t_closed : every (GhostNGram.checkLocal c3302M c3302S 1) c3302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3302tl c3302tr (by decide +kernel) c3302tl_closed c3302tr_closed
noncomputable def c3302 : VerifiedNonhalting4 := ⟨c3302M,
  GhostNGram.check_neverHalts c3302M c3302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3302t_closed)⟩
noncomputable def c3303M : Machine 4 := unpackMachine4 21185915437
noncomputable def c3303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c3303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcffff3f43fd03043c133f4332
noncomputable def c3303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3303tl c3303tr
noncomputable def c3303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3303t⟩
theorem c3303tl_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tl.values = true := by
  decide +kernel
theorem c3303tr_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303tr.values = true := by
  decide +kernel
theorem c3303t_closed : every (GhostNGram.checkLocal c3303M c3303S 1) c3303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3303tl c3303tr (by decide +kernel) c3303tl_closed c3303tr_closed
noncomputable def c3303 : VerifiedNonhalting4 := ⟨c3303M,
  GhostNGram.check_neverHalts c3303M c3303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3303t_closed)⟩
noncomputable def c3304M : Machine 4 := unpackMachine4 22465915437
noncomputable def c3304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c3304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff3ff7ffd33f7cfd0ff4332
noncomputable def c3304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3304tl c3304tr
noncomputable def c3304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3304t⟩
theorem c3304tl_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tl.values = true := by
  decide +kernel
theorem c3304tr_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304tr.values = true := by
  decide +kernel
theorem c3304t_closed : every (GhostNGram.checkLocal c3304M c3304S 1) c3304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3304tl c3304tr (by decide +kernel) c3304tl_closed c3304tr_closed
noncomputable def c3304 : VerifiedNonhalting4 := ⟨c3304M,
  GhostNGram.check_neverHalts c3304M c3304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3304t_closed)⟩
noncomputable def c3305M : Machine 4 := unpackMachine4 5825915457
noncomputable def c3305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcffc0cfcf3f3cf000c0c3033c0ff0
noncomputable def c3305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff40fd03070c1f0f70fd
noncomputable def c3305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3305tll c3305tlr
noncomputable def c3305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcff320ccb3323cc8033
noncomputable def c3305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfc03c0cfc33fccf
noncomputable def c3305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c3305trl c3305trr
noncomputable def c3305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3305tl c3305tr
noncomputable def c3305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3305t⟩
theorem c3305tll_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tll.values = true := by
  decide +kernel
theorem c3305tlr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tlr.values = true := by
  decide +kernel
theorem c3305tl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3305tll c3305tlr (by decide +kernel) c3305tll_closed c3305tlr_closed
theorem c3305trl_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305trl.values = true := by
  decide +kernel
theorem c3305trr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305trr.values = true := by
  decide +kernel
theorem c3305tr_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c3305trl c3305trr (by decide +kernel) c3305trl_closed c3305trr_closed
theorem c3305t_closed : every (GhostNGram.checkLocal c3305M c3305S 1) c3305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3305tl c3305tr (by decide +kernel) c3305tl_closed c3305tr_closed
noncomputable def c3305 : VerifiedNonhalting4 := ⟨c3305M,
  GhostNGram.check_neverHalts c3305M c3305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3305t_closed)⟩
noncomputable def c3306M : Machine 4 := unpackMachine4 12225915457
noncomputable def c3306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4ffc0307c3d33c0ff000c0c303cc0cfc
noncomputable def c3306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fcc30f333c332f3f43fdfff4033
noncomputable def c3306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3306tl c3306tr
noncomputable def c3306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3306t⟩
theorem c3306tl_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tl.values = true := by
  decide +kernel
theorem c3306tr_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306tr.values = true := by
  decide +kernel
theorem c3306t_closed : every (GhostNGram.checkLocal c3306M c3306S 1) c3306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3306tl c3306tr (by decide +kernel) c3306tl_closed c3306tr_closed
noncomputable def c3306 : VerifiedNonhalting4 := ⟨c3306M,
  GhostNGram.check_neverHalts c3306M c3306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3306t_closed)⟩
noncomputable def c3307M : Machine 4 := unpackMachine4 16065915457
noncomputable def c3307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0cc83fdfff43f3f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3307t⟩
theorem c3307t_closed : every (GhostNGram.checkLocal c3307M c3307S 1) c3307t.values = true := by
  decide +kernel
noncomputable def c3307 : VerifiedNonhalting4 := ⟨c3307M,
  GhostNGram.check_neverHalts c3307M c3307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3307t_closed)⟩
noncomputable def c3308M : Machine 4 := unpackMachine4 18625915457
noncomputable def c3308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c1f0f4cfd3fc0cfc00c3c3033c0ffc
noncomputable def c3308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ffff4332f0cccff
noncomputable def c3308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3308tl c3308tr
noncomputable def c3308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3308t⟩
theorem c3308tl_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tl.values = true := by
  decide +kernel
theorem c3308tr_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308tr.values = true := by
  decide +kernel
theorem c3308t_closed : every (GhostNGram.checkLocal c3308M c3308S 1) c3308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3308tl c3308tr (by decide +kernel) c3308tl_closed c3308tr_closed
noncomputable def c3308 : VerifiedNonhalting4 := ⟨c3308M,
  GhostNGram.check_neverHalts c3308M c3308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3308t_closed)⟩
noncomputable def c3309M : Machine 4 := unpackMachine4 21185915457
noncomputable def c3309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ffc03043c13fc0cfc00c0cf00fc03fc
noncomputable def c3309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0fffffdf3f43fd3ff4332
noncomputable def c3309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3309tl c3309tr
noncomputable def c3309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3309t⟩
theorem c3309tl_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tl.values = true := by
  decide +kernel
theorem c3309tr_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309tr.values = true := by
  decide +kernel
theorem c3309t_closed : every (GhostNGram.checkLocal c3309M c3309S 1) c3309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3309tl c3309tr (by decide +kernel) c3309tl_closed c3309tr_closed
noncomputable def c3309 : VerifiedNonhalting4 := ⟨c3309M,
  GhostNGram.check_neverHalts c3309M c3309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3309t_closed)⟩
noncomputable def c3310M : Machine 4 := unpackMachine4 22465915457
noncomputable def c3310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0cc83fdfff43f3f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3310t⟩
theorem c3310t_closed : every (GhostNGram.checkLocal c3310M c3310S 1) c3310t.values = true := by
  decide +kernel
noncomputable def c3310 : VerifiedNonhalting4 := ⟨c3310M,
  GhostNGram.check_neverHalts c3310M c3310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3310t_closed)⟩
noncomputable def c3311M : Machine 4 := unpackMachine4 25025915457
noncomputable def c3311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0cc83fdfff43f3f0f4ffc0304ff000c0cf033f3cfd
noncomputable def c3311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3311t⟩
theorem c3311t_closed : every (GhostNGram.checkLocal c3311M c3311S 1) c3311t.values = true := by
  decide +kernel
noncomputable def c3311 : VerifiedNonhalting4 := ⟨c3311M,
  GhostNGram.check_neverHalts c3311M c3311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3311t_closed)⟩
noncomputable def c3312M : Machine 4 := unpackMachine4 715515477
noncomputable def c3312tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc0c3f330fcfc3f030f0000c03030cc0c330f0
noncomputable def c3312tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fdf03f403fdc0ff400fdfcff000c1c030700fd
noncomputable def c3312tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c3312tll c3312tlr
noncomputable def c3312trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce3c03bf00e3c33bc332f00c80332c0ccbc00e
noncomputable def c3312trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3c3fcfcff33ffcff3f3c0fcfc3f33cfcc0ff3
noncomputable def c3312tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c3312trl c3312trr
noncomputable def c3312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c3312tl c3312tr
noncomputable def c3312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3312t⟩
theorem c3312tll_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tll.values = true := by
  decide +kernel
theorem c3312tlr_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tlr.values = true := by
  decide +kernel
theorem c3312tl_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c3312tll c3312tlr (by decide +kernel) c3312tll_closed c3312tlr_closed
theorem c3312trl_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312trl.values = true := by
  decide +kernel
theorem c3312trr_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312trr.values = true := by
  decide +kernel
theorem c3312tr_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c3312trl c3312trr (by decide +kernel) c3312trl_closed c3312trr_closed
theorem c3312t_closed : every (GhostNGram.checkLocal c3312M c3312S 2) c3312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c3312tl c3312tr (by decide +kernel) c3312tl_closed c3312tr_closed
noncomputable def c3312 : VerifiedNonhalting4 := ⟨c3312M,
  GhostNGram.check_neverHalts c3312M c3312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3312t_closed)⟩
noncomputable def c3313M : Machine 4 := unpackMachine4 731515477
noncomputable def c3313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4ffc03040fd33c0ff000c0c303cc0cfc
noncomputable def c3313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fc3bcceff3bc0e0cc800e3038f0e
noncomputable def c3313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3313tl c3313tr
noncomputable def c3313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3313t⟩
theorem c3313tl_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313tl.values = true := by
  decide +kernel
theorem c3313tr_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313tr.values = true := by
  decide +kernel
theorem c3313t_closed : every (GhostNGram.checkLocal c3313M c3313S 1) c3313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3313tl c3313tr (by decide +kernel) c3313tl_closed c3313tr_closed
noncomputable def c3313 : VerifiedNonhalting4 := ⟨c3313M,
  GhostNGram.check_neverHalts c3313M c3313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3313t_closed)⟩
noncomputable def c3314M : Machine 4 := unpackMachine4 757115477
noncomputable def c3314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30ccbc3ef3f8ffc0304ff000c0cf033f03fd
noncomputable def c3314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3314t⟩
theorem c3314t_closed : every (GhostNGram.checkLocal c3314M c3314S 1) c3314t.values = true := by
  decide +kernel
noncomputable def c3314 : VerifiedNonhalting4 := ⟨c3314M,
  GhostNGram.check_neverHalts c3314M c3314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3314t_closed)⟩
noncomputable def c3315M : Machine 4 := unpackMachine4 763515477
noncomputable def c3315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfef0f8cfe0ff833203043fd33f003033c0ff03ff03f2
noncomputable def c3315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3315t⟩
theorem c3315t_closed : every (GhostNGram.checkLocal c3315M c3315S 1) c3315t.values = true := by
  decide +kernel
noncomputable def c3315 : VerifiedNonhalting4 := ⟨c3315M,
  GhostNGram.check_neverHalts c3315M c3315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3315t_closed)⟩
noncomputable def c3316M : Machine 4 := unpackMachine4 8385915497
noncomputable def c3316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c3316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfc0cf0f3cfcf3cfc
noncomputable def c3316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3316tll c3316tlr
noncomputable def c3316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cff3333cfffdf3f43fd3ff4332
noncomputable def c3316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ff0f3fcfff3f03fccf
noncomputable def c3316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3316trl c3316trr
noncomputable def c3316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3316tl c3316tr
noncomputable def c3316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3316t⟩
theorem c3316tll_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tll.values = true := by
  decide +kernel
theorem c3316tlr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tlr.values = true := by
  decide +kernel
theorem c3316tl_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3316tll c3316tlr (by decide +kernel) c3316tll_closed c3316tlr_closed
theorem c3316trl_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316trl.values = true := by
  decide +kernel
theorem c3316trr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316trr.values = true := by
  decide +kernel
theorem c3316tr_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3316trl c3316trr (by decide +kernel) c3316trl_closed c3316trr_closed
theorem c3316t_closed : every (GhostNGram.checkLocal c3316M c3316S 1) c3316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3316tl c3316tr (by decide +kernel) c3316tl_closed c3316tr_closed
noncomputable def c3316 : VerifiedNonhalting4 := ⟨c3316M,
  GhostNGram.check_neverHalts c3316M c3316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3316t_closed)⟩
noncomputable def c3317M : Machine 4 := unpackMachine4 9665915497
noncomputable def c3317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffc0c040c133c0ff000c0c303cc0cfc
noncomputable def c3317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f033fccf0cc83f303f43fd00cbc0f
noncomputable def c3317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3317tl c3317tr
noncomputable def c3317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3317t⟩
theorem c3317tl_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tl.values = true := by
  decide +kernel
theorem c3317tr_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317tr.values = true := by
  decide +kernel
theorem c3317t_closed : every (GhostNGram.checkLocal c3317M c3317S 1) c3317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3317tl c3317tr (by decide +kernel) c3317tl_closed c3317tr_closed
noncomputable def c3317 : VerifiedNonhalting4 := ⟨c3317M,
  GhostNGram.check_neverHalts c3317M c3317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3317t_closed)⟩
noncomputable def c3318M : Machine 4 := unpackMachine4 16065915497
noncomputable def c3318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff00ff4033203fcc00c1000c030f00cff3f03d
noncomputable def c3318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3318t⟩
theorem c3318t_closed : every (GhostNGram.checkLocal c3318M c3318S 2) c3318t.values = true := by
  decide +kernel
noncomputable def c3318 : VerifiedNonhalting4 := ⟨c3318M,
  GhostNGram.check_neverHalts c3318M c3318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3318t_closed)⟩
noncomputable def c3319M : Machine 4 := unpackMachine4 21185915497
noncomputable def c3319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cc83f3f0fcffc0304ff000c0cf033f03fd
noncomputable def c3319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3319t⟩
theorem c3319t_closed : every (GhostNGram.checkLocal c3319M c3319S 1) c3319t.values = true := by
  decide +kernel
noncomputable def c3319 : VerifiedNonhalting4 := ⟨c3319M,
  GhostNGram.check_neverHalts c3319M c3319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3319t_closed)⟩
noncomputable def c3320M : Machine 4 := unpackMachine4 22465915497
noncomputable def c3320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffc3f33ff4332f0fccfd03043c133f003033c0ff03ff03fd
noncomputable def c3320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3320t⟩
theorem c3320t_closed : every (GhostNGram.checkLocal c3320M c3320S 1) c3320t.values = true := by
  decide +kernel
noncomputable def c3320 : VerifiedNonhalting4 := ⟨c3320M,
  GhostNGram.check_neverHalts c3320M c3320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3320t_closed)⟩
noncomputable def c3321M : Machine 4 := unpackMachine4 4619515217
noncomputable def c3321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3ce0fcc00e00c833203383fd03f4cfd3fc003030c0cf00304ffd
noncomputable def c3321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3321t⟩
theorem c3321t_closed : every (GhostNGram.checkLocal c3321M c3321S 1) c3321t.values = true := by
  decide +kernel
noncomputable def c3321 : VerifiedNonhalting4 := ⟨c3321M,
  GhostNGram.check_neverHalts c3321M c3321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3321t_closed)⟩
noncomputable def c3322M : Machine 4 := unpackMachine4 4622715217
noncomputable def c3322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd3fc0c0100c0c3033c00c1
noncomputable def c3322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c3ce0cc800e0338033
noncomputable def c3322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3322tl c3322tr
noncomputable def c3322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3322t⟩
theorem c3322tl_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tl.values = true := by
  decide +kernel
theorem c3322tr_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322tr.values = true := by
  decide +kernel
theorem c3322t_closed : every (GhostNGram.checkLocal c3322M c3322S 1) c3322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3322tl c3322tr (by decide +kernel) c3322tl_closed c3322tr_closed
noncomputable def c3322 : VerifiedNonhalting4 := ⟨c3322M,
  GhostNGram.check_neverHalts c3322M c3322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3322t_closed)⟩
noncomputable def c3323M : Machine 4 := unpackMachine4 4651515217
noncomputable def c3323tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdffc00c1c307cf000c3c3033c0ff0
noncomputable def c3323tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbffd0ff73fd3ff7c32
noncomputable def c3323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3323tll c3323tlr
noncomputable def c3323trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe30fbc3e03f8cfe
noncomputable def c3323trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c3323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c3323trl c3323trr
noncomputable def c3323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3323tl c3323tr
noncomputable def c3323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3323t⟩
theorem c3323tll_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tll.values = true := by
  decide +kernel
theorem c3323tlr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tlr.values = true := by
  decide +kernel
theorem c3323tl_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3323tll c3323tlr (by decide +kernel) c3323tll_closed c3323tlr_closed
theorem c3323trl_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323trl.values = true := by
  decide +kernel
theorem c3323trr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323trr.values = true := by
  decide +kernel
theorem c3323tr_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c3323trl c3323trr (by decide +kernel) c3323trl_closed c3323trr_closed
theorem c3323t_closed : every (GhostNGram.checkLocal c3323M c3323S 1) c3323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3323tl c3323tr (by decide +kernel) c3323tl_closed c3323tr_closed
noncomputable def c3323 : VerifiedNonhalting4 := ⟨c3323M,
  GhostNGram.check_neverHalts c3323M c3323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3323t_closed)⟩
noncomputable def c3324M : Machine 4 := unpackMachine4 4654715217
noncomputable def c3324tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c0103070c1f3c0ff000c0c3033c3ff0
noncomputable def c3324tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332fff70320ccb3fd33f7cfd0ff4ffd
noncomputable def c3324tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3324tll c3324tlr
noncomputable def c3324trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fecff8c33f0f80fefccb03e30fb0fe
noncomputable def c3324trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cc0fcfccff3ffccccf
noncomputable def c3324tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3324trl c3324trr
noncomputable def c3324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3324tl c3324tr
noncomputable def c3324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3324t⟩
theorem c3324tll_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tll.values = true := by
  decide +kernel
theorem c3324tlr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tlr.values = true := by
  decide +kernel
theorem c3324tl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3324tll c3324tlr (by decide +kernel) c3324tll_closed c3324tlr_closed
theorem c3324trl_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324trl.values = true := by
  decide +kernel
theorem c3324trr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324trr.values = true := by
  decide +kernel
theorem c3324tr_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3324trl c3324trr (by decide +kernel) c3324trl_closed c3324trr_closed
theorem c3324t_closed : every (GhostNGram.checkLocal c3324M c3324S 1) c3324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3324tl c3324tr (by decide +kernel) c3324tl_closed c3324tr_closed
noncomputable def c3324 : VerifiedNonhalting4 := ⟨c3324M,
  GhostNGram.check_neverHalts c3324M c3324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3324t_closed)⟩
noncomputable def c3325M : Machine 4 := unpackMachine4 5899515217
noncomputable def c3325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03040fd33f4ff000c0c3033c0c01
noncomputable def c3325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300c833200383f3
noncomputable def c3325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3325tl c3325tr
noncomputable def c3325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3325t⟩
theorem c3325tl_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tl.values = true := by
  decide +kernel
theorem c3325tr_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325tr.values = true := by
  decide +kernel
theorem c3325t_closed : every (GhostNGram.checkLocal c3325M c3325S 1) c3325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3325tl c3325tr (by decide +kernel) c3325tl_closed c3325tr_closed
noncomputable def c3325 : VerifiedNonhalting4 := ⟨c3325M,
  GhostNGram.check_neverHalts c3325M c3325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3325t_closed)⟩
noncomputable def c3326M : Machine 4 := unpackMachine4 5931515217
noncomputable def c3326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c133f4ff000c3c3033c0c01
noncomputable def c3326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03330c833200f83f3
noncomputable def c3326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3326tl c3326tr
noncomputable def c3326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3326t⟩
theorem c3326tl_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tl.values = true := by
  decide +kernel
theorem c3326tr_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326tr.values = true := by
  decide +kernel
theorem c3326t_closed : every (GhostNGram.checkLocal c3326M c3326S 1) c3326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3326tl c3326tr (by decide +kernel) c3326tl_closed c3326tr_closed
noncomputable def c3326 : VerifiedNonhalting4 := ⟨c3326M,
  GhostNGram.check_neverHalts c3326M c3326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3326t_closed)⟩
noncomputable def c3327M : Machine 4 := unpackMachine4 14849915237
noncomputable def c3327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33000cc030ff000c0cf0f3c3ff0
noncomputable def c3327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307fcc03073cc3333ccc0f30fcc
noncomputable def c3327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c3327tll c3327tlr
noncomputable def c3327trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8ffdf3f43fdcff7ffd
noncomputable def c3327trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c3327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3327trl c3327trr
noncomputable def c3327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3327tl c3327tr
noncomputable def c3327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3327t⟩
theorem c3327tll_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tll.values = true := by
  decide +kernel
theorem c3327tlr_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tlr.values = true := by
  decide +kernel
theorem c3327tl_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c3327tll c3327tlr (by decide +kernel) c3327tll_closed c3327tlr_closed
theorem c3327trl_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327trl.values = true := by
  decide +kernel
theorem c3327trr_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327trr.values = true := by
  decide +kernel
theorem c3327tr_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3327trl c3327trr (by decide +kernel) c3327trl_closed c3327trr_closed
theorem c3327t_closed : every (GhostNGram.checkLocal c3327M c3327S 1) c3327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3327tl c3327tr (by decide +kernel) c3327tl_closed c3327tr_closed
noncomputable def c3327 : VerifiedNonhalting4 := ⟨c3327M,
  GhostNGram.check_neverHalts c3327M c3327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3327t_closed)⟩
noncomputable def c3328M : Machine 4 := unpackMachine4 17419515217
noncomputable def c3328tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdffc00c1c307cf000c0c3033c0ff0
noncomputable def c3328tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332fff40320ccb3fd33f7cfd0ff4ffd
noncomputable def c3328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3328tll c3328tlr
noncomputable def c3328trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f380cefcc800ec03b0ce
noncomputable def c3328trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3ff383f3cfcfff3
noncomputable def c3328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c3328trl c3328trr
noncomputable def c3328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3328tl c3328tr
noncomputable def c3328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3328t⟩
theorem c3328tll_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tll.values = true := by
  decide +kernel
theorem c3328tlr_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tlr.values = true := by
  decide +kernel
theorem c3328tl_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3328tll c3328tlr (by decide +kernel) c3328tll_closed c3328tlr_closed
theorem c3328trl_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328trl.values = true := by
  decide +kernel
theorem c3328trr_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328trr.values = true := by
  decide +kernel
theorem c3328tr_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c3328trl c3328trr (by decide +kernel) c3328trl_closed c3328trr_closed
theorem c3328t_closed : every (GhostNGram.checkLocal c3328M c3328S 1) c3328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3328tl c3328tr (by decide +kernel) c3328tl_closed c3328tr_closed
noncomputable def c3328 : VerifiedNonhalting4 := ⟨c3328M,
  GhostNGram.check_neverHalts c3328M c3328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3328t_closed)⟩
noncomputable def c3329M : Machine 4 := unpackMachine4 17422715217
noncomputable def c3329tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc0c010307cf000c3c3033c0ff0
noncomputable def c3329tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3230c8332ccc8ffdf3f43fdcff7ffd
noncomputable def c3329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3329tll c3329tlr
noncomputable def c3329trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333f3bfce00cccce003b00e303bcce
noncomputable def c3329trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fff03fcfccff3ffcf0ff
noncomputable def c3329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3329trl c3329trr
noncomputable def c3329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3329tl c3329tr
noncomputable def c3329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3329t⟩
theorem c3329tll_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tll.values = true := by
  decide +kernel
theorem c3329tlr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tlr.values = true := by
  decide +kernel
theorem c3329tl_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3329tll c3329tlr (by decide +kernel) c3329tll_closed c3329tlr_closed
theorem c3329trl_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329trl.values = true := by
  decide +kernel
theorem c3329trr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329trr.values = true := by
  decide +kernel
theorem c3329tr_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3329trl c3329trr (by decide +kernel) c3329trl_closed c3329trr_closed
theorem c3329t_closed : every (GhostNGram.checkLocal c3329M c3329S 1) c3329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3329tl c3329tr (by decide +kernel) c3329tl_closed c3329tr_closed
noncomputable def c3329 : VerifiedNonhalting4 := ⟨c3329M,
  GhostNGram.check_neverHalts c3329M c3329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3329t_closed)⟩
noncomputable def c3330M : Machine 4 := unpackMachine4 17451515217
noncomputable def c3330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcfd0ff4ffd3fc00c100c3c3033c0cfd
noncomputable def c3330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c3330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3330tl c3330tr
noncomputable def c3330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3330t⟩
theorem c3330tl_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330tl.values = true := by
  decide +kernel
theorem c3330tr_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330tr.values = true := by
  decide +kernel
theorem c3330t_closed : every (GhostNGram.checkLocal c3330M c3330S 1) c3330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3330tl c3330tr (by decide +kernel) c3330tl_closed c3330tr_closed
noncomputable def c3330 : VerifiedNonhalting4 := ⟨c3330M,
  GhostNGram.check_neverHalts c3330M c3330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3330t_closed)⟩
noncomputable def c3331M : Machine 4 := unpackMachine4 17454715217
noncomputable def c3331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332f3f43fd3ff7c010304cf000c3c303fc0cfd
noncomputable def c3331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0ffcff0fffffef0cfcfef0f8cfe3ff83f3
noncomputable def c3331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3331tl c3331tr
noncomputable def c3331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3331t⟩
theorem c3331tl_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tl.values = true := by
  decide +kernel
theorem c3331tr_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331tr.values = true := by
  decide +kernel
theorem c3331t_closed : every (GhostNGram.checkLocal c3331M c3331S 1) c3331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3331tl c3331tr (by decide +kernel) c3331tl_closed c3331tr_closed
noncomputable def c3331 : VerifiedNonhalting4 := ⟨c3331M,
  GhostNGram.check_neverHalts c3331M c3331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3331t_closed)⟩
noncomputable def c3332M : Machine 4 := unpackMachine4 18699515217
noncomputable def c3332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1ffc3c010307cf000c0c3033c0ff0
noncomputable def c3332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c3332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3332tll c3332tlr
noncomputable def c3332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc330fccc0eccc8f32fccbc0e
noncomputable def c3332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcffffcfc3f33fc3ff
noncomputable def c3332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c3332trl c3332trr
noncomputable def c3332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3332tl c3332tr
noncomputable def c3332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3332t⟩
theorem c3332tll_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tll.values = true := by
  decide +kernel
theorem c3332tlr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tlr.values = true := by
  decide +kernel
theorem c3332tl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3332tll c3332tlr (by decide +kernel) c3332tll_closed c3332tlr_closed
theorem c3332trl_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332trl.values = true := by
  decide +kernel
theorem c3332trr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332trr.values = true := by
  decide +kernel
theorem c3332tr_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c3332trl c3332trr (by decide +kernel) c3332trl_closed c3332trr_closed
theorem c3332t_closed : every (GhostNGram.checkLocal c3332M c3332S 1) c3332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3332tl c3332tr (by decide +kernel) c3332tl_closed c3332tr_closed
noncomputable def c3332 : VerifiedNonhalting4 := ⟨c3332M,
  GhostNGram.check_neverHalts c3332M c3332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3332t_closed)⟩
noncomputable def c3333M : Machine 4 := unpackMachine4 18731515217
noncomputable def c3333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c8cfdf3f43fd3fc3c0100c3c3033c00c1
noncomputable def c3333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f30fbc3ef0cccff
noncomputable def c3333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3333tl c3333tr
noncomputable def c3333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3333t⟩
theorem c3333tl_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tl.values = true := by
  decide +kernel
theorem c3333tr_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333tr.values = true := by
  decide +kernel
theorem c3333t_closed : every (GhostNGram.checkLocal c3333M c3333S 1) c3333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3333tl c3333tr (by decide +kernel) c3333tl_closed c3333tr_closed
noncomputable def c3333 : VerifiedNonhalting4 := ⟨c3333M,
  GhostNGram.check_neverHalts c3333M c3333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3333t_closed)⟩
noncomputable def c3334M : Machine 4 := unpackMachine4 23809915237
noncomputable def c3334tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xefe0073a5c3f28000d531fca000354c01f801ce9700038003990000000006028a50000180e514000143394780039b0
noncomputable def c3334tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fca0073cbd000001cf27794500036293f2801cf2f5ef78e77e6c000e39df9b00778e77e6c3bde39df9b00000003201
noncomputable def c3334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2129767381596) c3334tll c3334tlr
noncomputable def c3334trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef7cefb7f27f2801b1ea8003cefb7f201df3bedfc80004efb3823f2201cef95fc88073be500000190e08fca006c7aa
noncomputable def c3334trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bf839e634c07e0e798d33bf839e634cefe0e77dc7000039e520c0000e77da701f839df71defe0e77dc7
noncomputable def c3334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128104896498) c3334trl c3334trr
noncomputable def c3334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208433637) c3334tl c3334tr
noncomputable def c3334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cee01cc0018000), (unpackWindows 11 3 5 0xf7f0efe00fc7f287e51ef79def01dfca280038000), c3334t⟩
theorem c3334tll_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tll.values = true := by
  decide +kernel
theorem c3334tlr_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tlr.values = true := by
  decide +kernel
theorem c3334tl_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2129767381596) c3334tll c3334tlr (by decide +kernel) c3334tll_closed c3334tlr_closed
theorem c3334trl_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334trl.values = true := by
  decide +kernel
theorem c3334trr_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334trr.values = true := by
  decide +kernel
theorem c3334tr_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128104896498) c3334trl c3334trr (by decide +kernel) c3334trl_closed c3334trr_closed
theorem c3334t_closed : every (GhostNGram.checkLocal c3334M c3334S 2) c3334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208433637) c3334tl c3334tr (by decide +kernel) c3334tl_closed c3334tr_closed
noncomputable def c3334 : VerifiedNonhalting4 := ⟨c3334M,
  GhostNGram.check_neverHalts c3334M c3334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3334t_closed)⟩
noncomputable def c3335M : Machine 4 := unpackMachine4 837115237
noncomputable def c3335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb033230ff403fdc0ff7c3fd00304c0ccf033330f0000c030f0c003300c1
noncomputable def c3335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3ce03fcf33cef0cc833ce3cf3b0ff3
noncomputable def c3335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c3335tl c3335tr
noncomputable def c3335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3335t⟩
theorem c3335tl_closed : every (GhostNGram.checkLocal c3335M c3335S 2) c3335tl.values = true := by
  decide +kernel
theorem c3335tr_closed : every (GhostNGram.checkLocal c3335M c3335S 2) c3335tr.values = true := by
  decide +kernel
theorem c3335t_closed : every (GhostNGram.checkLocal c3335M c3335S 2) c3335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c3335tl c3335tr (by decide +kernel) c3335tl_closed c3335tr_closed
noncomputable def c3335 : VerifiedNonhalting4 := ⟨c3335M,
  GhostNGram.check_neverHalts c3335M c3335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3335t_closed)⟩
noncomputable def c3336M : Machine 4 := unpackMachine4 837115277
noncomputable def c3336tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc8c332f0ff703fd30ff40332c0307c0cc0030730f0000c030f03033003fd
noncomputable def c3336tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcff3ce03fcf33cec003833ce3cf3b0ff3
noncomputable def c3336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c3336tl c3336tr
noncomputable def c3336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3336t⟩
theorem c3336tl_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336tl.values = true := by
  decide +kernel
theorem c3336tr_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336tr.values = true := by
  decide +kernel
theorem c3336t_closed : every (GhostNGram.checkLocal c3336M c3336S 2) c3336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c3336tl c3336tr (by decide +kernel) c3336tl_closed c3336tr_closed
noncomputable def c3336 : VerifiedNonhalting4 := ⟨c3336M,
  GhostNGram.check_neverHalts c3336M c3336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3336t_closed)⟩
noncomputable def c3337M : Machine 4 := unpackMachine4 837115337
noncomputable def c3337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f383fd03040fd0ccb0ccc03330c33c003030c0f303fc33cc
noncomputable def c3337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3337t⟩
theorem c3337t_closed : every (GhostNGram.checkLocal c3337M c3337S 1) c3337t.values = true := by
  decide +kernel
noncomputable def c3337 : VerifiedNonhalting4 := ⟨c3337M,
  GhostNGram.check_neverHalts c3337M c3337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3337t_closed)⟩
noncomputable def c3338M : Machine 4 := unpackMachine4 837115357
noncomputable def c3338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3330cc330ff000c033033c300c
noncomputable def c3338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383323c040c10ff400e
noncomputable def c3338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c3338tl c3338tr
noncomputable def c3338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3338t⟩
theorem c3338tl_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tl.values = true := by
  decide +kernel
theorem c3338tr_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338tr.values = true := by
  decide +kernel
theorem c3338t_closed : every (GhostNGram.checkLocal c3338M c3338S 1) c3338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c3338tl c3338tr (by decide +kernel) c3338tl_closed c3338tr_closed
noncomputable def c3338 : VerifiedNonhalting4 := ⟨c3338M,
  GhostNGram.check_neverHalts c3338M c3338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3338t_closed)⟩
noncomputable def c3339M : Machine 4 := unpackMachine4 837115537
noncomputable def c3339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30ff4332333b0fccff0ff000c0cf0c0f00c1
noncomputable def c3339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3339t⟩
theorem c3339t_closed : every (GhostNGram.checkLocal c3339M c3339S 1) c3339t.values = true := by
  decide +kernel
noncomputable def c3339 : VerifiedNonhalting4 := ⟨c3339M,
  GhostNGram.check_neverHalts c3339M c3339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3339t_closed)⟩
noncomputable def c3340M : Machine 4 := unpackMachine4 837115557
noncomputable def c3340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c0f30fccff03f000c00f033c0ff0
noncomputable def c3340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383320f04fc10ff430e
noncomputable def c3340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3340tl c3340tr
noncomputable def c3340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3340t⟩
theorem c3340tl_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tl.values = true := by
  decide +kernel
theorem c3340tr_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340tr.values = true := by
  decide +kernel
theorem c3340t_closed : every (GhostNGram.checkLocal c3340M c3340S 1) c3340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3340tl c3340tr (by decide +kernel) c3340tl_closed c3340tr_closed
noncomputable def c3340 : VerifiedNonhalting4 := ⟨c3340M,
  GhostNGram.check_neverHalts c3340M c3340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3340t_closed)⟩
noncomputable def c3341M : Machine 4 := unpackMachine4 837115577
noncomputable def c3341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fcf3f303c00c0cf03fc3c3c
noncomputable def c3341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f38cf203043fd0cc8ff2
noncomputable def c3341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3341tl c3341tr
noncomputable def c3341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3341t⟩
theorem c3341tl_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341tl.values = true := by
  decide +kernel
theorem c3341tr_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341tr.values = true := by
  decide +kernel
theorem c3341t_closed : every (GhostNGram.checkLocal c3341M c3341S 1) c3341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3341tl c3341tr (by decide +kernel) c3341tl_closed c3341tr_closed
noncomputable def c3341 : VerifiedNonhalting4 := ⟨c3341M,
  GhostNGram.check_neverHalts c3341M c3341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3341t_closed)⟩
noncomputable def c3342M : Machine 4 := unpackMachine4 837115597
noncomputable def c3342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f07cc10f040c1c3f33fc3304ff00fc33f0c3c0030c0c00f033c303c
noncomputable def c3342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff30fccff333ccfceff3bcf33338f0efc3bc0e0ff43320c3bcce
noncomputable def c3342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c3342tl c3342tr
noncomputable def c3342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3342t⟩
theorem c3342tl_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tl.values = true := by
  decide +kernel
theorem c3342tr_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342tr.values = true := by
  decide +kernel
theorem c3342t_closed : every (GhostNGram.checkLocal c3342M c3342S 1) c3342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c3342tl c3342tr (by decide +kernel) c3342tl_closed c3342tr_closed
noncomputable def c3342 : VerifiedNonhalting4 := ⟨c3342M,
  GhostNGram.check_neverHalts c3342M c3342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3342t_closed)⟩
noncomputable def c3343M : Machine 4 := unpackMachine4 5960315217
noncomputable def c3343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f700103070c1f3c0ff000c3c3033c3ff0
noncomputable def c3343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8c32f0c8332cff4ffd33f7cfd0ff7ffd
noncomputable def c3343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3343tll c3343tlr
noncomputable def c3343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03333cfcf3f338fcefccbc0e333bfce
noncomputable def c3343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3fcfff3003f0cf
noncomputable def c3343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3343trl c3343trr
noncomputable def c3343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c3343tl c3343tr
noncomputable def c3343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3343t⟩
theorem c3343tll_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tll.values = true := by
  decide +kernel
theorem c3343tlr_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tlr.values = true := by
  decide +kernel
theorem c3343tl_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3343tll c3343tlr (by decide +kernel) c3343tll_closed c3343tlr_closed
theorem c3343trl_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343trl.values = true := by
  decide +kernel
theorem c3343trr_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343trr.values = true := by
  decide +kernel
theorem c3343tr_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3343trl c3343trr (by decide +kernel) c3343trl_closed c3343trr_closed
theorem c3343t_closed : every (GhostNGram.checkLocal c3343M c3343S 1) c3343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c3343tl c3343tr (by decide +kernel) c3343tl_closed c3343tr_closed
noncomputable def c3343 : VerifiedNonhalting4 := ⟨c3343M,
  GhostNGram.check_neverHalts c3343M c3343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3343t_closed)⟩
noncomputable def c3344M : Machine 4 := unpackMachine4 18760315217
noncomputable def c3344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03bc320ccb3fdf3f43fd30cb0fd030703d3fc0030f0c0cf0c004cfd
noncomputable def c3344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffff3f0ffcff0fcccf3f3cffcef338fcef0ccff3
noncomputable def c3344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3344tl c3344tr
noncomputable def c3344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3344t⟩
theorem c3344tl_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344tl.values = true := by
  decide +kernel
theorem c3344tr_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344tr.values = true := by
  decide +kernel
theorem c3344t_closed : every (GhostNGram.checkLocal c3344M c3344S 1) c3344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3344tl c3344tr (by decide +kernel) c3344tl_closed c3344tr_closed
noncomputable def c3344 : VerifiedNonhalting4 := ⟨c3344M,
  GhostNGram.check_neverHalts c3344M c3344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3344t_closed)⟩
noncomputable def c3345M : Machine 4 := unpackMachine4 23880315217
noncomputable def c3345tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fdf00f4c0fdf03f7c001000c3f0300c3c000c1
noncomputable def c3345tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce00ccbf00e3c338f03200ff4c3fdf0ff7f032
noncomputable def c3345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3345tll c3345tlr
noncomputable def c3345trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f3fff38f0f3fc3cc3fce3cf3bf3ce03f38ffce
noncomputable def c3345trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcfff3fcfcc0ff30ffcffff3
noncomputable def c3345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c3345trl c3345trr
noncomputable def c3345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c3345tl c3345tr
noncomputable def c3345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3345t⟩
theorem c3345tll_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tll.values = true := by
  decide +kernel
theorem c3345tlr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tlr.values = true := by
  decide +kernel
theorem c3345tl_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3345tll c3345tlr (by decide +kernel) c3345tll_closed c3345tlr_closed
theorem c3345trl_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trl.values = true := by
  decide +kernel
theorem c3345trr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345trr.values = true := by
  decide +kernel
theorem c3345tr_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c3345trl c3345trr (by decide +kernel) c3345trl_closed c3345trr_closed
theorem c3345t_closed : every (GhostNGram.checkLocal c3345M c3345S 2) c3345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c3345tl c3345tr (by decide +kernel) c3345tl_closed c3345tr_closed
noncomputable def c3345 : VerifiedNonhalting4 := ⟨c3345M,
  GhostNGram.check_neverHalts c3345M c3345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3345t_closed)⟩
noncomputable def c3346M : Machine 4 := unpackMachine4 843515217
noncomputable def c3346tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ff400fdc03f403fdcc3c000c1000c030300c3c300c1
noncomputable def c3346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00e30ccbc332c00380332f0ff40032c00cb0332
noncomputable def c3346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3346tll c3346tlr
noncomputable def c3346trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f33cf3bf3ce00fcc33cef033830cecc33b33ce
noncomputable def c3346trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f0fcc0ff3c3fcfcff3
noncomputable def c3346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c3346trl c3346trr
noncomputable def c3346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3346tl c3346tr
noncomputable def c3346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3346t⟩
theorem c3346tll_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tll.values = true := by
  decide +kernel
theorem c3346tlr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tlr.values = true := by
  decide +kernel
theorem c3346tl_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3346tll c3346tlr (by decide +kernel) c3346tll_closed c3346tlr_closed
theorem c3346trl_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346trl.values = true := by
  decide +kernel
theorem c3346trr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346trr.values = true := by
  decide +kernel
theorem c3346tr_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c3346trl c3346trr (by decide +kernel) c3346trl_closed c3346trr_closed
theorem c3346t_closed : every (GhostNGram.checkLocal c3346M c3346S 2) c3346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3346tl c3346tr (by decide +kernel) c3346tl_closed c3346tr_closed
noncomputable def c3346 : VerifiedNonhalting4 := ⟨c3346M,
  GhostNGram.check_neverHalts c3346M c3346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3346t_closed)⟩
noncomputable def c3347M : Machine 4 := unpackMachine4 3406715217
noncomputable def c3347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f7ff000040c133c3cf000c0c30f0c0ff0
noncomputable def c3347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c3347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3347tll c3347tlr
noncomputable def c3347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfceff3b0333038cceccc8f32fccbcce
noncomputable def c3347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffcf00f0fcf3f33fcf0cf
noncomputable def c3347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c3347trl c3347trr
noncomputable def c3347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c3347tl c3347tr
noncomputable def c3347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3347t⟩
theorem c3347tll_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tll.values = true := by
  decide +kernel
theorem c3347tlr_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tlr.values = true := by
  decide +kernel
theorem c3347tl_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3347tll c3347tlr (by decide +kernel) c3347tll_closed c3347tlr_closed
theorem c3347trl_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347trl.values = true := by
  decide +kernel
theorem c3347trr_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347trr.values = true := by
  decide +kernel
theorem c3347tr_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c3347trl c3347trr (by decide +kernel) c3347trl_closed c3347trr_closed
theorem c3347t_closed : every (GhostNGram.checkLocal c3347M c3347S 1) c3347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c3347tl c3347tr (by decide +kernel) c3347tl_closed c3347tr_closed
noncomputable def c3347 : VerifiedNonhalting4 := ⟨c3347M,
  GhostNGram.check_neverHalts c3347M c3347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3347t_closed)⟩
noncomputable def c3348M : Machine 4 := unpackMachine4 4686715217
noncomputable def c3348tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c3348tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb3323ff7ffdf3f43fdcff4032
noncomputable def c3348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3348tll c3348tlr
noncomputable def c3348trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330fcf3ce3f3bfce333bcce00380cec3383ce
noncomputable def c3348trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc03c0cf3fcfff3003f0cf
noncomputable def c3348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3348trl c3348trr
noncomputable def c3348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c3348tl c3348tr
noncomputable def c3348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3348t⟩
theorem c3348tll_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tll.values = true := by
  decide +kernel
theorem c3348tlr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tlr.values = true := by
  decide +kernel
theorem c3348tl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3348tll c3348tlr (by decide +kernel) c3348tll_closed c3348tlr_closed
theorem c3348trl_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348trl.values = true := by
  decide +kernel
theorem c3348trr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348trr.values = true := by
  decide +kernel
theorem c3348tr_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3348trl c3348trr (by decide +kernel) c3348trl_closed c3348trr_closed
theorem c3348t_closed : every (GhostNGram.checkLocal c3348M c3348S 1) c3348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c3348tl c3348tr (by decide +kernel) c3348tl_closed c3348tr_closed
noncomputable def c3348 : VerifiedNonhalting4 := ⟨c3348M,
  GhostNGram.check_neverHalts c3348M c3348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3348t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
