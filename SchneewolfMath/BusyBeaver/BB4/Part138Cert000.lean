import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c0M : Machine 4 := unpackMachine4 66243237
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf32fcc8cc3c30433200c300c0307332
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 69467257
noncomputable def c1tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33000cc0300ccc3c03f000c303003c33f0
noncomputable def c1tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c304cc1cf300010307cc1
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1tll c1tlr
noncomputable def c1trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc38f32fcc800ec0c833203343cd00cb332
noncomputable def c1trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0c3ce3c3bf0e0338c03
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tll.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tlr.values = true := by
  decide +kernel
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trl.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trr.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 69475257
noncomputable def c2tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0307c0ccc000400c1c03c0c00c000c0c030003c0c0cc
noncomputable def c2tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc8c032f00c8033230f07c3c1cc30403c1c0f07000d
noncomputable def c2tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c2tll c2tlr
noncomputable def c2trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3b3f323fccbff3233ccbcf32f0cc80f32c3cc83f32
noncomputable def c2trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0c33c3ccf0cf3c3cc00c30c330c3bc30e0000f30c3
noncomputable def c2tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c2trl c2trr
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2t⟩
theorem c2tll_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tll.values = true := by
  decide +kernel
theorem c2tlr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tlr.values = true := by
  decide +kernel
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c2tll c2tlr (by decide +kernel) c2tll_closed c2tlr_closed
theorem c2trl_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trl.values = true := by
  decide +kernel
theorem c2trr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2trr.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 2) c2tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c2trl c2trr (by decide +kernel) c2trl_closed c2trr_closed
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 2) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 69547257
noncomputable def c3tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x700cc3333ccc3c03f000c303003c33f0
noncomputable def c3tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3f07fc100f43c1c304cc1f3073c1
noncomputable def c3tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3tll c3tlr
noncomputable def c3trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3bf32303830e0ccb33200cb03230c8f32
noncomputable def c3trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0cc03fc38cce3f3bc03
noncomputable def c3tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c3trl c3trr
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tll_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tll.values = true := by
  decide +kernel
theorem c3tlr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tlr.values = true := by
  decide +kernel
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3tll c3tlr (by decide +kernel) c3tll_closed c3tlr_closed
theorem c3trl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trl.values = true := by
  decide +kernel
theorem c3trr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3trr.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c3trl c3trr (by decide +kernel) c3trl_closed c3trr_closed
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 69555257
noncomputable def c4tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0307c0ccc000400c1c03c0c00c000c0c030003c0c0cc
noncomputable def c4tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc8c032f00c8033230f07c3c1cc30403c1c0f07003d
noncomputable def c4tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c4tll c4tlr
noncomputable def c4trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3b3f323fccbff3233ccbcf32f0cc80f32c3cc83f32
noncomputable def c4trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0c33c3ccf0cf3c3cc00c30c330c3bc30e0c00f30c3
noncomputable def c4tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c4trl c4trr
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4t⟩
theorem c4tll_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tll.values = true := by
  decide +kernel
theorem c4tlr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tlr.values = true := by
  decide +kernel
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c4tll c4tlr (by decide +kernel) c4tll_closed c4tlr_closed
theorem c4trl_closed : every (GhostNGram.checkLocal c4M c4S 2) c4trl.values = true := by
  decide +kernel
theorem c4trr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4trr.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 2) c4tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c4trl c4trr (by decide +kernel) c4trl_closed c4trr_closed
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 72643257
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cc1f30403200040c100c3030c0330c1
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff0e300ccc30c3b30eccc8f32fcc8f0e
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 1355843257
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304032c0c80c1c30700c00c30300004cc1
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3303ff0e300ccc30c3b30efcc80f2c3c8f0e
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 2635843257
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8332c0cbcc100c8c32c307001030700c00c30300004cc1
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3303fc03fc38c03330c30ecc380f23ccbf32c3c8f0e
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 3915843257
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304032c0c80c1c30700c00c30300004cc1
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3303ff0e300ccc30c3b30efcc80f2c3c8f0e
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 5195843257
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304032c0c80c1c30700c00c30300004cc1
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0fc00cc03330f30e3c3b0f2fcc80f20c3bf0e
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 7755843257
noncomputable def c10tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83323307cc100c8001030400c00c3030c0330c1
noncomputable def c10tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0ffc38c03330c30ecc380f23ccbf32c3c8f0e
noncomputable def c10t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c10tl c10tr
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c10t⟩
theorem c10tl_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tl.values = true := by
  decide +kernel
theorem c10tr_closed : every (GhostNGram.checkLocal c10M c10S 1) c10tr.values = true := by
  decide +kernel
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c10tl c10tr (by decide +kernel) c10tl_closed c10tr_closed
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 10315843257
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccb032f3040320cc80c1c30700c00c30300004cc1
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0ffc38c03330c30ecc3800e03cb0f2c038f0e
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 11595843257
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8032c0cb33233040c1c30700c00c30300007cc1
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cc0ff30fc03330c00fc00ff0e000f30ec3c830e3c38c03
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 15435843257
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc80323307cc1c0cbc01030700c00c303000070c1
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc330fcc033c3bf0e330fc0e0c3b0f2fcc80f2303b30e
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 16715843257
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb032f304032f0c80c1c30700c00c30300004cc1
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3f300fc03330f30e3c3b0f2fcc80f20c3bf0e
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 17995843257
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304032c0c80c1c30700c00c30300004cc1
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3f300fc03330f30e3c3b0f2fcc80f20c3bf0e
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 23115843257
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccb032f3040320cc80c1c30700c00c30300004cc1
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc330fcc03033b0ce330f30e3c3800e03cb0f20c3bf0e
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 79043257
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83323307cc100c8001030400c00c3030c0330c1
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cc03030f0c3cc38f0e3ccbf320c3bf0e
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 85467257
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee45f94c290001ca6e474ee40f94c290000000c805cd772fcbd03b90000080400051512010001ca2a320003df94db801ddca29110077000040c00000000601cd70000180000e3e536e1cd7007cbd0
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xee6df94763000f4545c4cee68f947633b9a0001c4c0090f9456e00257e515b8003800371301dc01f28d807700046a201ddca61a8800000643823b9a3e5f8e4ee6df97e390000a890e0807772fca36
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023947062841) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x397e007cbf2e3e5efca0f94a2a3ca280018000), (unpackWindows 4 3 5 0x1dc77340038000), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023947062841) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 85547257
noncomputable def c19tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3f5bb000783fd640c01e19f59030078000040c000000006020d8000018000019f586000780fd640c
noncomputable def c19tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x836001bdfe00d87b3ecd88360000dfe00d83dfecd80001eb2a5500d8007ecd8036037fb3600d865fecd8
noncomputable def c19tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006464704) c19tlll c19tllr
noncomputable def c19tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc8060d867d97f83c1000008060d80fd97f88360f7bdfe20d865ef7f88361ecbdfe20d83fd97f8
noncomputable def c19tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c1af7bfd04f06806ff413c1a37bfd0400967d6d290001eb76a740090fd6d290024ff5b4a4f068003f41
noncomputable def c19tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128725505) c19tlrl c19tlrr
noncomputable def c19tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257019926520) c19tll c19tlr
noncomputable def c19trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c1197fb564f040dfed593c10f7fb564006e7d9f413c1becbfd040068fd9f41001aff67d04f04007ed59
noncomputable def c19trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e037facd807867da6a201e001facd80780fda6a200000190e08000586438201e00011a880783fda6a2
noncomputable def c19trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1031995125081) c19trll c19trlr
noncomputable def c19trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe000e04c00ae7d65763c1a000204c00a8fd657601e197facd80007b3eb360001eb69b2800abfd6576
noncomputable def c19trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c1becfa1acf06bdfe86b3c1b97fa1acf06807e86b001a3f5a1ac006bfd686b001b9f5a1acf068dfe86b
noncomputable def c19trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1068251155) c19trrl c19trrr
noncomputable def c19tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32277261110) c19trl c19trr
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032643870529) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1ecfb2ff3dfe1bfc01fb3ecbfd91fb39f59feb0fd6f65f97bdef78def00dfeb0c0018000), (unpackWindows 5 3 5 0xf03c1a00340038000), c19t⟩
theorem c19tlll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlll.values = true := by
  decide +kernel
theorem c19tllr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tllr.values = true := by
  decide +kernel
theorem c19tll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006464704) c19tlll c19tllr (by decide +kernel) c19tlll_closed c19tllr_closed
theorem c19tlrl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlrl.values = true := by
  decide +kernel
theorem c19tlrr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlrr.values = true := by
  decide +kernel
theorem c19tlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128725505) c19tlrl c19tlrr (by decide +kernel) c19tlrl_closed c19tlrr_closed
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257019926520) c19tll c19tlr (by decide +kernel) c19tll_closed c19tlr_closed
theorem c19trll_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trll.values = true := by
  decide +kernel
theorem c19trlr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trlr.values = true := by
  decide +kernel
theorem c19trl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1031995125081) c19trll c19trlr (by decide +kernel) c19trll_closed c19trlr_closed
theorem c19trrl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trrl.values = true := by
  decide +kernel
theorem c19trrr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trrr.values = true := by
  decide +kernel
theorem c19trr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1068251155) c19trrl c19trrr (by decide +kernel) c19trrl_closed c19trrr_closed
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32277261110) c19trl c19trr (by decide +kernel) c19trl_closed c19trr_closed
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032643870529) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 85595257
noncomputable def c20tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x143d40034d38050f5000034e0103d40034d38000751381a29f0000881a7d66400750381a29f103d40000d3800001c381a7d4002104e06963400021381a7d0001d400000a0c0000000000c0143d40000030000840381a58d000074e069f50
noncomputable def c20tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2103d34d38144750f4d34e0512103c34d38144840f0034e0511d43c00d38144750f0d34e05100002069f808400000000c40100002069f647543d44d34d38050f5034d34e0103d44d34d3801d42800001004750f0000e051
noncomputable def c20tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 285684266226560) c20tll c20tlr
noncomputable def c20trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d40d381a3e0075000e068f802100d381a3e00750381c3ca8000069f807020075000043ca801d44e070f2a00859381a35f484164d381c6900858381a35f484160d381c692105800e071a4750a0d381c691d42934e071a4000000310702
noncomputable def c20trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d43d34e051cc000781a7d4831d43c34e051cc750f003814732103c34e051cc840f4d38147300022068d416c750f000014130001c0003504c02104e070f5a0075134e068f802100e070f5a00001a7d9200c840f00381473
noncomputable def c20tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2269038254654) c20trl c20trr
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128685813800041) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x134e00d38000e081a7d381a0e06934d30d34c00d30000c0000), (unpackWindows 7 3 6 0x1d400840750f2103c00080001c0000), c20t⟩
theorem c20tll_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tll.values = true := by
  decide +kernel
theorem c20tlr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tlr.values = true := by
  decide +kernel
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 285684266226560) c20tll c20tlr (by decide +kernel) c20tll_closed c20tlr_closed
theorem c20trl_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trl.values = true := by
  decide +kernel
theorem c20trr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20trr.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 2) c20tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2269038254654) c20trl c20trr (by decide +kernel) c20trl_closed c20trr_closed
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 2) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128685813800041) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 88643257
noncomputable def c21tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e4e931000e39464c4000464e2010000000c8040003a4e2013b16000e4c407649d28b801d928ca2e0076000040c000000006018b6000018001d801ca2e0ec40000201
noncomputable def c21tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xee93984c003c64e6133b16000184c0038003613000e393984c0004a3271e01d8001168800049c4382000f19464c4000006438200012749c78076007272e
noncomputable def c21t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000675633) c21tl c21tr
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x128ca4e900728ca2e944728c64e749c39380018000), (unpackWindows 4 3 5 0x1d8762c0038000), c21t⟩
theorem c21tl_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tl.values = true := by
  decide +kernel
theorem c21tr_closed : every (GhostNGram.checkLocal c21M c21S 2) c21tr.values = true := by
  decide +kernel
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 2) c21t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000675633) c21tl c21tr (by decide +kernel) c21tl_closed c21tr_closed
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 91843257
noncomputable def c22tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e8d6b5b60f9a00036d801e801b5b6007a0dad6d801e836da70007a35b69c000000000601cb7000018001dc000103007a4db69c0
noncomputable def c22tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf69b6d440038dadb51000ed6b6d44003cdadb510000000c804ee58003b3901e969b5b6007a36d36d83b90000080407c806db51
noncomputable def c22tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32830576344) c22tll c22tlr
noncomputable def c22trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dc01da0b80004db681e000169da07807700045a200013b40e0800036d081e00000190e080005a103820000db40e0800035b681e
noncomputable def c22trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3da76a43000e36da90c003b5b6a43000f36da90c003b6d0a43000e36da198ee58000713000e000dc4c07c8076a43
noncomputable def c22tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955059386) c22trl c22trr
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 997014353) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b4db66b6c36d803b36d36da169b66d6b5ad1b5a01b40018000), (unpackWindows 5 3 5 0xf901dc772c0038000), c22t⟩
theorem c22tll_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tll.values = true := by
  decide +kernel
theorem c22tlr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tlr.values = true := by
  decide +kernel
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32830576344) c22tll c22tlr (by decide +kernel) c22tll_closed c22tlr_closed
theorem c22trl_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trl.values = true := by
  decide +kernel
theorem c22trr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22trr.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 2) c22tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955059386) c22trl c22trr (by decide +kernel) c22trl_closed c22trr_closed
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 2) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 997014353) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 95043257
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33043cc1cc30700c10c3040cc1c0004c00c30c300330000c0c03030cc000c1
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c30c30f00f3c03cc30cc30ecc00cc332300c8033200c380c03
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 2) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 2) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 101467257
noncomputable def c24tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004c0c0007cf000c303033c300c
noncomputable def c24tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8fcdff343cdc304cc1f3073cd
noncomputable def c24tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c24tll c24tlr
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330f0fefcf80fe300f33efcc833eccc8c32f0c83323cc8f3e
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tll_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tll.values = true := by
  decide +kernel
theorem c24tlr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tlr.values = true := by
  decide +kernel
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c24tll c24tlr (by decide +kernel) c24tll_closed c24tlr_closed
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 101547257
noncomputable def c25tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc007c0c0007cf000c303033c300c
noncomputable def c25tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffdfff43fdc304cc1f3073fd
noncomputable def c25tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c25tll c25tlr
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330fcfefcf8cfe300f33efcc833eccc8c32f0c83323cc8f3e
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tll_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tll.values = true := by
  decide +kernel
theorem c25tlr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tlr.values = true := by
  decide +kernel
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c25tll c25tlr (by decide +kernel) c25tll_closed c25tlr_closed
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 101595257
noncomputable def c26tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303cc30f3000ccc033003cccc3c0000c000c0c0300c3c0c00c
noncomputable def c26tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fd30ff400fdc03f403fd0c30730c1c000400c1c0304003d
noncomputable def c26tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c26tll c26tlr
noncomputable def c26trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030030f033e30cf83003c0cc8c332c00c8c03200cc8033e
noncomputable def c26trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f0fc333f0c3fc3c0f0cc3c30c30f30c300f0c0fc3
noncomputable def c26tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c26trl c26trr
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c26t⟩
theorem c26tll_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tll.values = true := by
  decide +kernel
theorem c26tlr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tlr.values = true := by
  decide +kernel
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c26tll c26tlr (by decide +kernel) c26tll_closed c26tlr_closed
theorem c26trl_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trl.values = true := by
  decide +kernel
theorem c26trr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26trr.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 2) c26tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c26trl c26trr (by decide +kernel) c26trl_closed c26trr_closed
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 2) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 104643257
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cc1f30403200040c100c3030c0330c1
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc30cfb33eccc8f32fcc8f3e
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 1387843257
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304032c0c80c1c30700c00c30300004cc1
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f03ff3e300ccc30cfb33efcc8cf2f3c8f3e
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 2667843257
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8332c0cbcc100c8c32c307001030700c00c30300004cc1
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f03fc03fcf8c03330c33eccf8cf23ccbf32f3c8f3e
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 3947843257
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304032c0c80c1c30700c00c30300004cc1
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f03ff3e300ccc30cfb33efcc8cf2f3c8f3e
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 1) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 5227843257
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304032c0c80c1c30700c00c30300004cc1
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc0fc00cc03330f33e3cfbcf2fcc8cf20cfbf3e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 7787843257
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32c0c8c32f3070c13304032c007c0c000700c00c303030300c1
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc0ff00ff3e300ccc3ccfbcf20cfbf32ccc8f3233c8f3e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 10347843257
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32f0c8032c0c833233040c1c30700c00c30300007cc1
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f03fc03fcf8c03330c33eccf8c3e33cbcf2f0f8f3e
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 11627843257
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23ccbf320cc8032c0cb33233040c1c30700c00c30300007cc1
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f003ccc3f30f00f300c003c00cf3e0cfb33efcfbc03
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 15467843257
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb332c0cbcc100cbc32c307c01030700c00c30300004cc1
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc3ff00ff3e300ccc3ccfbc3e0cfbcf2fcc8cf230f8f3e
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 16747843257
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb032f304032f0c80c1c30700c00c30300004cc1
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc3f300fc03330f33e3cfbcf2fcc8cf20cfbf3e
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 18027843257
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304032c0c80c1c30700c00c30300004cc1
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc3f300fc03330f33e3cfbcf2fcc8cf20cfbf3e
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 23147843257
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32f0c8032c0c833233040c1c30700c00c30300007cc1
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc3ff00fcfe300ccc3fcfb33e3cfbc3e33cbcf20cf8cfe
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 111043257
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cc1f30403200040c100c3030c0330c1
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3e300ccc30cfb33eccc8f32fcc8f3e
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
