import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c2507M : Machine 4 := unpackMachine4 21376699257
noncomputable def c2507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f00ccc33f0cc00d000800100c00cc0304302
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  decide +kernel
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 21376747257
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0803d30080c100c00ccc3330c1
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf02c0cfc33
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 21376771257
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f30ff43020fcc03d03043c1033003003c03f00f300fd
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 21376779257
noncomputable def c2510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080f30304030033003d
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2510t⟩
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 1) c2510t.values = true := by
  decide +kernel
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 21376787257
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd03303cc00c00f00fc00c1
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fcc03f03083c203ccc3f
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 1) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 21379843277
noncomputable def c2512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00380f303040300330302
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2512t⟩
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  decide +kernel
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 21383043277
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f00ccc33f0cc0020c0800100c00cc030400e
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 21386243277
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc03330cfc33000830200c00cc030400e
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 21389443277
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc33f0cc0f30c0800e00c00cc0304033
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 21395843277
noncomputable def c2516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00380f303040300330302
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2516t⟩
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  decide +kernel
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 21399043277
noncomputable def c2517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f00ccc33f0cc0020c0800100c00cc030400e
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  decide +kernel
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 21415043277
noncomputable def c2518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03cc0c100c00cc3004302
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2518t⟩
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  decide +kernel
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 21418243277
noncomputable def c2519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc08c020c080c100c00ccc3330c1
noncomputable def c2519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc0803ec0cfc33
noncomputable def c2519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2519tl c2519tr
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2519t⟩
theorem c2519tl_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tl.values = true := by
  decide +kernel
theorem c2519tr_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519tr.values = true := by
  decide +kernel
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2519tl c2519tr (by decide +kernel) c2519tl_closed c2519tr_closed
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 21427843277
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f303f83fe0fcc30203043c1033003003c03f00f3003e
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 21431043277
noncomputable def c2521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00f80f303040300330302
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2521t⟩
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  decide +kernel
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 21434243277
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf083c10c080c203303cc00c00f00fc00c1
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fcc03f03f83fe03ccc3f
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 21376643297
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f0fcc03f03fc30203043c1033003003c03f00f300f3
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 21376643337
noncomputable def c2524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc0c100c03300330302
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2524t⟩
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  decide +kernel
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 21376651357
noncomputable def c2525tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc0c33003cc0cf300ff0000c000f000fc000cc
noncomputable def c2525tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3008030d03c3403c100c040f01003040fc1
noncomputable def c2525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2525tll c2525tlr
noncomputable def c2525trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03f30cfcc00f303c08033303ccc30f3
noncomputable def c2525trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf3ff0fffcf0ff0c0fcf03f0c3fc33ff
noncomputable def c2525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c2525trl c2525trr
noncomputable def c2525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c2525tl c2525tr
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2525t⟩
theorem c2525tll_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tll.values = true := by
  decide +kernel
theorem c2525tlr_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tlr.values = true := by
  decide +kernel
theorem c2525tl_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2525tll c2525tlr (by decide +kernel) c2525tll_closed c2525tlr_closed
theorem c2525trl_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525trl.values = true := by
  decide +kernel
theorem c2525trr_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525trr.values = true := by
  decide +kernel
theorem c2525tr_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c2525trl c2525trr (by decide +kernel) c2525trl_closed c2525trr_closed
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 2) c2525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c2525tl c2525tr (by decide +kernel) c2525tl_closed c2525tr_closed
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 21376659357
noncomputable def c2526t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f3c0fc00f300c0803330c3cc00c100c3430cc000c000cc00c040c02
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2526t⟩
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  decide +kernel
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 21376667357
noncomputable def c2527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3003cc0cf300fcc03fc000cc000c000f000fc030cc
noncomputable def c2527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3080c0200c080f0203f04030d03c0400c100f040f0d
noncomputable def c2527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c2527tll c2527tlr
noncomputable def c2527trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33f303fcc3ff3003cc30f303f08033303ccc03f3
noncomputable def c2527trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff3c3fc03ff3c0fc00ff0c3fc33ff
noncomputable def c2527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c2527trl c2527trr
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2527t⟩
theorem c2527tll_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tll.values = true := by
  decide +kernel
theorem c2527tlr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tlr.values = true := by
  decide +kernel
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c2527tll c2527tlr (by decide +kernel) c2527tll_closed c2527tlr_closed
theorem c2527trl_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527trl.values = true := by
  decide +kernel
theorem c2527trr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527trr.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c2527trl c2527trr (by decide +kernel) c2527trl_closed c2527trr_closed
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 2) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 21376675357
noncomputable def c2528t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f3c0fc00f300c0803330c3cc00c100c3430cc000c000cc00c040c02
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2528t⟩
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528t.values = true := by
  decide +kernel
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 21376691357
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0df03430d00343010304c0df3300cc3330c0c00c000cf030001
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3ff3cc0f333ccc3f3ccfc330ccc033000830230cff33
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 21376699357
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340020c34c0df034f0d03040010c04ccc00c00ccf33000d
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f33cfcf3f0fcf33fccfc3300ccc330ccc0f3
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 21376707357
noncomputable def c2531t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f3c0fc00f300c0803330c3cc00c100c3430cc000c000cc00c040c02
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2531t⟩
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531t.values = true := by
  decide +kernel
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 21376715357
noncomputable def c2532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3010f30fccff30ccc00c00f00333ccc
noncomputable def c2532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc30200cff0d0f0430d3c34002
noncomputable def c2532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2532tll c2532tlr
noncomputable def c2532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30cccf33fccccf3
noncomputable def c2532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c2532trl c2532trr
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2532t⟩
theorem c2532tll_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tll.values = true := by
  decide +kernel
theorem c2532tlr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tlr.values = true := by
  decide +kernel
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2532tll c2532tlr (by decide +kernel) c2532tll_closed c2532tlr_closed
theorem c2532trl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532trl.values = true := by
  decide +kernel
theorem c2532trr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532trr.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c2532trl c2532trr (by decide +kernel) c2532trl_closed c2532trr_closed
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 21376731357
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdfcf433d3cf43fd0c04cccf333cf000c0cf003300c1
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fccf3f3cfc3ffccc3333cccc330c08033f0cc0f3
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 21376755357
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc080333cf7f3d00083010304ccc00c00ccf33033d
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcf330ffc3ffccc0f3f0cc3333ccccf3
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 21376771357
noncomputable def c2535tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3010f30fccff30ccc00c00f00333ccc
noncomputable def c2535tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc30200cff3d0f0433d3cf4002
noncomputable def c2535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2535tll c2535tlr
noncomputable def c2535trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfcf30fcc0f30cccf33fccccf3
noncomputable def c2535trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2535trl c2535trr
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2535t⟩
theorem c2535tll_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tll.values = true := by
  decide +kernel
theorem c2535tlr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tlr.values = true := by
  decide +kernel
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2535tll c2535tlr (by decide +kernel) c2535tll_closed c2535tlr_closed
theorem c2535trl_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535trl.values = true := by
  decide +kernel
theorem c2535trr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535trr.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2535trl c2535trr (by decide +kernel) c2535trl_closed c2535trr_closed
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 21376779357
noncomputable def c2536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07fcc0c040c1f3303cc00c00cc3330fcc
noncomputable def c2536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x20ff4ffdfff4cfd3cf7f3d03f7cfd
noncomputable def c2536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2536tll c2536tlr
noncomputable def c2536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f333cfcf30cccf3300ccc33f0cff33
noncomputable def c2536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c2536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2536trl c2536trr
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2536t⟩
theorem c2536tll_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tll.values = true := by
  decide +kernel
theorem c2536tlr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tlr.values = true := by
  decide +kernel
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2536tll c2536tlr (by decide +kernel) c2536tll_closed c2536tlr_closed
theorem c2536trl_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536trl.values = true := by
  decide +kernel
theorem c2536trr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536trr.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2536trl c2536trr (by decide +kernel) c2536trl_closed c2536trr_closed
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 21376787357
noncomputable def c2537tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3010f33003cc0cf3030cc000c00cf0003300ccc
noncomputable def c2537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33300c080f02033080f3d0030403c100cf40c02
noncomputable def c2537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c2537tll c2537tlr
noncomputable def c2537trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0cfcc303f3c0fc3cf3003cc30f3033cc03f3
noncomputable def c2537trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3fcf0ff0f3fcff3f3ccfc0f3f0fcfc30ff
noncomputable def c2537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c2537trl c2537trr
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c2537t⟩
theorem c2537tll_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tll.values = true := by
  decide +kernel
theorem c2537tlr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tlr.values = true := by
  decide +kernel
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c2537tll c2537tlr (by decide +kernel) c2537tll_closed c2537tlr_closed
theorem c2537trl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537trl.values = true := by
  decide +kernel
theorem c2537trr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537trr.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c2537trl c2537trr (by decide +kernel) c2537trl_closed c2537trr_closed
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 21376795357
noncomputable def c2538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3010f30fccff30ccc00c03f00333ccc
noncomputable def c2538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc30200cff3d0f0433d3cf4002
noncomputable def c2538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2538tll c2538tlr
noncomputable def c2538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30cccf33fccccf3
noncomputable def c2538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff0fcf3ffcfccff
noncomputable def c2538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2538trl c2538trr
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2538t⟩
theorem c2538tll_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tll.values = true := by
  decide +kernel
theorem c2538tlr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tlr.values = true := by
  decide +kernel
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2538tll c2538tlr (by decide +kernel) c2538tll_closed c2538tlr_closed
theorem c2538trl_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538trl.values = true := by
  decide +kernel
theorem c2538trr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538trr.values = true := by
  decide +kernel
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2538trl c2538trr (by decide +kernel) c2538trl_closed c2538trr_closed
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 21376643377
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc3f03040300330302
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 21376643397
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303cc0c10f0430233303cc00c00f00330fcc
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33f0fccff330fcf3f
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 21376675437
noncomputable def c2541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x304ffcfff3cfc03f0cfc0ff0c3c3fc3ff0f3c0030f0c0cf00fc3c3c
noncomputable def c2541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3ffcfff0ff30fc0ff33fc3f30c080f33f34ccdf3343cdff3703f
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2541t⟩
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tl.values = true := by
  decide +kernel
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541tr.values = true := by
  decide +kernel
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 21376691437
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f00fc33f0f3cf0f033cfcf3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3cfccff0fcc30203ccc3f3f37ccd0f340c13ff3ffc3337fcd
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 21376699437
noncomputable def c2543tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc3cf3f3c03f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2543tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3337c0d0c34f0d030400d3ff3ffc0004c0d
noncomputable def c2543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2543tll c2543tlr
noncomputable def c2543trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf30cccf33fccc03330cc0023f37fcd0c0bc33
noncomputable def c2543trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3f0fccff3ffccf3f
noncomputable def c2543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2543trl c2543trr
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543tll_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tll.values = true := by
  decide +kernel
theorem c2543tlr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tlr.values = true := by
  decide +kernel
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2543tll c2543tlr (by decide +kernel) c2543tll_closed c2543tlr_closed
theorem c2543trl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543trl.values = true := by
  decide +kernel
theorem c2543trr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543trr.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2543trl c2543trr (by decide +kernel) c2543trl_closed c2543trr_closed
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 21376715437
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffcfccff0cfc3f330fcf3f0c08fcdff34ccd03043c1f3340f3
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 21376771437
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc30203cccfdfff00c1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 21376779437
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0f30fccc3f3ff7ffd33f7cfd0ff4302
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 21376795437
noncomputable def c2547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33fc3ff0c080f30f04cfdf3f43f3
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2547t⟩
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tl.values = true := by
  decide +kernel
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 21376667457
noncomputable def c2548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c0dc0080c100c00fcc3f30c1
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf0200cfc33
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2548t⟩
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tl.values = true := by
  decide +kernel
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 21376675457
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3ccc33fc0b033f0cf3023034302030403003f30fcc304f02
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 21376699457
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330fcc330c08033f0cc00d303400100c00fc0304002
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 21376715457
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0f04c0d3c343fc00c00f003f00c1
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cfcf3f33fc03f0c080f30fccc3f
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 21376747457
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c3df0080c100c00fcc3f30c1
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf02c0cfc33
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 21376779457
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f33ff43020fcccfd30f40fd030403003f03fc0f043fd
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 21376795457
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f43fc00c03f003f00c1
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0c080f30fcc0ff
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 21379843477
noncomputable def c2555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fcc3c03f000c303003c33f0
noncomputable def c2555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02cf04fc1ff07cc103070c133043c1
noncomputable def c2555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2555tll c2555tlr
noncomputable def c2555trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f38f0efc38cce303830ecc08f02fc0b30e
noncomputable def c2555trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffcfccc3f33ff0f330cfc3303cc3f3
noncomputable def c2555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2555trl c2555trr
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2555t⟩
theorem c2555tll_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tll.values = true := by
  decide +kernel
theorem c2555tlr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tlr.values = true := by
  decide +kernel
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2555tll c2555tlr (by decide +kernel) c2555tll_closed c2555tlr_closed
theorem c2555trl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555trl.values = true := by
  decide +kernel
theorem c2555trr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555trr.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2555trl c2555trr (by decide +kernel) c2555trl_closed c2555trr_closed
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 21383043477
noncomputable def c2556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c304c02f00b00100c00fcc3f00c1
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf0333c0bf023038c33
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2556t⟩
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tl.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 21386243477
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b0020c080c100c00fcc3f30c1
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc08c0e00cfc33
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 21389443477
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3ccc33303b033f0ccf020c0b302030403003f30fcc307f02
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 21395843477
noncomputable def c2559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203070c130080fc00c003cc0f30fc
noncomputable def c2559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf0333c0bf023038c33
noncomputable def c2559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2559tl c2559tr
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2559t⟩
theorem c2559tl_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tl.values = true := by
  decide +kernel
theorem c2559tr_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559tr.values = true := by
  decide +kernel
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2559tl c2559tr (by decide +kernel) c2559tl_closed c2559tr_closed
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 21405443477
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e0f0430230383fc00c00f003f00c1
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cfcf3f33fc03f3f380f30fccc3f
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 21415043477
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03cc0c100c00fcf004302
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 21418243477
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0bc020c080c100c00fcc3f30c1
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc08c3ec0cfc33
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 21434243477
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83020f08c3e0ff00c100c03f003f03c1
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3f30ff8ffe03ccc3f
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 21437443477
noncomputable def c2564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83c10c083fc00c03f003f00c1
noncomputable def c2564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f3ff80f30fcc0ff
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2564t⟩
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tl.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tr.values = true := by
  decide +kernel
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 21376643537
noncomputable def c2565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03cc3f330fc0c10f040fc00c03f00ff0302
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2565t⟩
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  decide +kernel
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 21376643557
noncomputable def c2566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0f30fccc3f03043c100c00fc0ff0302
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2566t⟩
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  decide +kernel
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 21376643577
noncomputable def c2567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc0f30fcc0ff0c080c10f040fc00c03f00ff03c2
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2567t⟩
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  decide +kernel
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 21376643597
noncomputable def c2568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f330fccff030430200c00fc0ff00f3
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2568t⟩
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  decide +kernel
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 22656651237
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080f3030403000300cd
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 22656651257
noncomputable def c2570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f00ccc33f0cc0cd000800100c000c0304302
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2570t⟩
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  decide +kernel
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 22656651277
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc03330cfc33033400200c000c0304302
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 22656651297
noncomputable def c2572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc33f0cc0f3033430200c000c0304033
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2572t⟩
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  decide +kernel
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 22656651337
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080f3030403000300cd
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 22656651357
noncomputable def c2574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f00ccc33f0cc0cd000800100c000c0304302
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2574t⟩
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  decide +kernel
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 22656651477
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b0cd300b0c100c003c03040cd
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf02c0cfc33
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 22656651537
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f30f343020fcc3c10ff00c100f003003c03f003f00cd
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 22656651557
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080f3030403000f00cd
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 22656651577
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03080f300fc0cd00c003c0304302
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 22659867217
noncomputable def c2579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00380f303340300304302
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2579t⟩
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  decide +kernel
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 22675867217
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00380f303340300304302
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 22691867217
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e03cc0cd00c0c300304302
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 22707867217
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f303f83fe0fcc30203343cd030403003c03f00f0403e
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 22656675217
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cc03f03340300304302
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 22656691217
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc0cd00c03300304302
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 22656699217
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3340020334f0dfc34ccdf03400d303430100c0001030430d
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f33cfcf3f0fcf33fccfc3300ccc330ccc0f3
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 22656707217
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc3f03340300304302
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 22656715217
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f33ccc3f0cfc3020ccc0cd00c00c133340f3
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 22656731277
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b0fdc00b0c100c0c0c03040fd
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf0200cfc33
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 22656731297
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3ccc33fc0b033f0cf302c3f4302c30403030300c103f4f02
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 22656731337
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30203cc0c100c000c30300fd
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 22656731397
noncomputable def c2591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f300fc0fd00c0c0c0304302
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2591t⟩
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  decide +kernel
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 22656731477
noncomputable def c2592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b0fdf00b0c100c0c3c03040fd
noncomputable def c2592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf02c0cfc33
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2592t⟩
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tl.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tr.values = true := by
  decide +kernel
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 22656731537
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fc3ff00fc00c03f030f0cfc
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f303f43fd0c083f3
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 22656731597
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f03cc3f303fc3fd0f040fd3ff003030f0cfc0304302
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 22691947217
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc30230fbc3e03f4cfd00c3c300307cfd
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 22656771217
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03cc3f330fc0fd0ff40c100c03f00f04302
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 22656779217
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0f30fccc3f03f43fd00c00c10f04302
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 22656787217
noncomputable def c2598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f330fccff0f083fd0c083c100c00c103f40f3
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2598t⟩
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  decide +kernel
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 22656795217
noncomputable def c2599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f330fccff0ff430200c00c103f40f3
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2599t⟩
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  decide +kernel
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 23939843257
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f00ccc33f0cc0020c0800100c000c03040ce
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 23939843337
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03380f303040300030302
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 23939843457
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00380ce03cc0c100c003c3004302
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 23939843537
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f303383ce0fcc3c10ff00c100f003003c03f003f0302
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 23943051217
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03380f300340300304302
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 23943091217
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03380f300340300304302
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 23943171217
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f303383ce0fcc3fd00f40fd030403003c03f00f04302
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 23955843217
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0f330fc30200c033003040ce
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 23959091217
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0fcf03f0f0fc30f300ccc00f30c0fc00ce030080302003040030030c0030100c3430ce
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 2) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 23959171217
noncomputable def c2609tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf403c100cf40f01000c00cf000c0400c1
noncomputable def c2609tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf383cce00f3830ce00c080f02003380cce
noncomputable def c2609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c2609tll c2609tlr
noncomputable def c2609trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc03f30cfcc0cf303ccc00f30c3cc3cf3
noncomputable def c2609trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3fcf0ff0f3fcff3f0ccfcf33f0fcfc30ff
noncomputable def c2609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c2609trl c2609trr
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c2609t⟩
theorem c2609tll_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609tll.values = true := by
  decide +kernel
theorem c2609tlr_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609tlr.values = true := by
  decide +kernel
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c2609tll c2609tlr (by decide +kernel) c2609tll_closed c2609tlr_closed
theorem c2609trl_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609trl.values = true := by
  decide +kernel
theorem c2609trr_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609trr.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c2609trl c2609trr (by decide +kernel) c2609trl_closed c2609trr_closed
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 2) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 23971843257
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302300bc020c080c100c0c0cc0070c1
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf033fc080fec3f8c33
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 23971843277
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc0b0c100c0c0c0307002
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc3303fb0fe00cfc33
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 23971843337
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe03cc0c100c000c3030302
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 23971843477
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc0b0c100c0c3c0307c02
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc3303fb0fec0cfc33
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 23971843537
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fc3ff00fc00c03f030f0cfc
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f30c080fe0ff83f3
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 23975051217
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc33e03f80f33304c0d00c30300304302
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 23987843217
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03cc3f330fc30203f80c100c03f00f043fe
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 23991043217
noncomputable def c2617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0f30fccc3f0c080fe00c00c10f043fe
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2617t⟩
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  decide +kernel
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 2432643257
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803303cc0020c0800100c000c03040c2
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 2432643277
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c200cc0f3000830200c000c03040c2
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 2432659437
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc00f0f08302030803303340c1003403c00c0c300004002
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 2432675437
noncomputable def c2621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c203cc00f03040cd00c0c3000f0302
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2621t⟩
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  decide +kernel
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 2432691437
noncomputable def c2622tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c033000c0c30f0c0f30
noncomputable def c2622tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0f3cfcf3c3cffc003c30f033c
noncomputable def c2622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c2622tll c2622tlr
noncomputable def c2622trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340cd3337ffcf3f03fc3ff00c1
noncomputable def c2622trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033c3c23f37fcd0c080f3
noncomputable def c2622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2622trl c2622trr
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2622t⟩
theorem c2622tll_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tll.values = true := by
  decide +kernel
theorem c2622tlr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tlr.values = true := by
  decide +kernel
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c2622tll c2622tlr (by decide +kernel) c2622tll_closed c2622tlr_closed
theorem c2622trl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622trl.values = true := by
  decide +kernel
theorem c2622trr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622trr.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2622trl c2622trr (by decide +kernel) c2622trl_closed c2622trr_closed
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 2432699437
noncomputable def c2623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff000f03f033c3cf03fc0f30fcc3c3000c0c300cc00f0
noncomputable def c2623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x43010ff0ffcfff00fc33f0f3cf0f033cfcf3cfc
noncomputable def c2623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c2623tll c2623tlr
noncomputable def c2623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd0334ccdf33430d3c34c0d0f0400df037f0d
noncomputable def c2623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0fcc00f0c3c0330ccc0c200083020f080f3
noncomputable def c2623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2623trl c2623trr
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2623t⟩
theorem c2623tll_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tll.values = true := by
  decide +kernel
theorem c2623tlr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tlr.values = true := by
  decide +kernel
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c2623tll c2623tlr (by decide +kernel) c2623tll_closed c2623tlr_closed
theorem c2623trl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623trl.values = true := by
  decide +kernel
theorem c2623trr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623trr.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2623trl c2623trr (by decide +kernel) c2623trl_closed c2623trr_closed
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 2432707437
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c203cc0c100c0c3000f00cd
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 2432715437
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd0c33400fc0030403c1003c0003c000c030303c0c0303c
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c03f300c3c00cf03f08033303c080cc200f0800f3
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 2432771437
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffc03f0cfcf3f003c30f3c3000c0c300fc3c3c
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3c203cc3f333f7cfd03043c103f4302
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 2432779437
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03043fc33f3cfc3ff0c3cf0f3c3000c0c3000f00fc
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0f080f30fccffdfff7cfd03f4cfd0ff4302
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 2432787437
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0c083c203cc0c100c0c3000f00fd
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 2432795437
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c03f30033c0fc200c0803c2003cc00fd003f000c1000f000300c0c0f0300c0f030fd
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 2) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 2435843457
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e03cc0c100c003c3004302
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 2439043457
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00cc3c200380f30c080c1000800100c003c30040c2
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 2442243457
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0330f0800e03cc0020c08c0100c003c03040c2
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 2445443457
noncomputable def c2633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf003803303cc3020308c0100c003c03043c2
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2633t⟩
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  decide +kernel
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 2451843457
noncomputable def c2634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e03cc0c100c003c3004302
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2634t⟩
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  decide +kernel
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 2455043457
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf00cc3c200380f30c080c1000800100c003c30040c2
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 2458243457
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0330f0800e03cc0020c08c0100c003c03040c2
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 2461443457
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf003803303cc3020308c0100c003c03043c2
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 2471043457
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03cc0c100c003c3004302
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 2474243457
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308302cc08f0203070c100c003c3004c02
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0f3c03c0cfc0fb033cf08fc200f80f3
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 2477443457
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ecf08fc23c08302cc083c2c304c01030403c00c3030c0f0cc1
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33cccf303f0f333cc0cf30cc3fecff80fe0cfb33ec3f80f3
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 2487043457
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03cc0c100c003c3004302
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 2490243457
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c200f80f3030430200c003c30040c2
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 2493443457
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03cc0c100c003c3004302
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 2432643477
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc20c0b3023c0b0c100c003c0304c02
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033c0f3cf08fc2c0cf0f3
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 2451843497
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c20033800c1033040302000f0033c000c0033003cc00f3c
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c33f30ffcc00cf0c3cc0cf303f383033003cc3cf3
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 2455043497
noncomputable def c2646tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c03f0cfc333000c30300cc00f0
noncomputable def c2646tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0073fc00070fc0cf333c03f03fc
noncomputable def c2646tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2646tlll c2646tllr
noncomputable def c2646tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c10c073013c070c1
noncomputable def c2646tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc308f020308302000b002300b302
noncomputable def c2646tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2646tlrl c2646tlrr
noncomputable def c2646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c2646tll c2646tlr
noncomputable def c2646trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33830ecc3800e0f0b3c23f0b00e
noncomputable def c2646trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccf0330f3b3ce00ccc33
noncomputable def c2646trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2646trll c2646trlr
noncomputable def c2646trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03f3f3c3cccf30fccff3
noncomputable def c2646trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfcc3cf0f033cccf
noncomputable def c2646trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c2646trrl c2646trrr
noncomputable def c2646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2646trl c2646trr
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2646t⟩
theorem c2646tlll_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tlll.values = true := by
  decide +kernel
theorem c2646tllr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tllr.values = true := by
  decide +kernel
theorem c2646tll_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2646tlll c2646tllr (by decide +kernel) c2646tlll_closed c2646tllr_closed
theorem c2646tlrl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tlrl.values = true := by
  decide +kernel
theorem c2646tlrr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tlrr.values = true := by
  decide +kernel
theorem c2646tlr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2646tlrl c2646tlrr (by decide +kernel) c2646tlrl_closed c2646tlrr_closed
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c2646tll c2646tlr (by decide +kernel) c2646tll_closed c2646tlr_closed
theorem c2646trll_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646trll.values = true := by
  decide +kernel
theorem c2646trlr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646trlr.values = true := by
  decide +kernel
theorem c2646trl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2646trll c2646trlr (by decide +kernel) c2646trll_closed c2646trlr_closed
theorem c2646trrl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646trrl.values = true := by
  decide +kernel
theorem c2646trrr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646trrr.values = true := by
  decide +kernel
theorem c2646trr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c2646trrl c2646trrr (by decide +kernel) c2646trrl_closed c2646trrr_closed
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2646trl c2646trr (by decide +kernel) c2646trl_closed c2646trr_closed
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 2467843497
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30cccfef3fbc330f080c10c08c3c00c003cf0f00fe
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 2487043497
noncomputable def c2648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c2648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf020f08fc10c0b30233043c1cff00c1c3073c1
noncomputable def c2648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2648tll c2648tlr
noncomputable def c2648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf3fe30ccf3303fb0fe3f0833eccf83fe
noncomputable def c2648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3f0cf333c3cf303cf0f0fcf3f33fcc0cf
noncomputable def c2648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2648trl c2648trr
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2648t⟩
theorem c2648tll_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tll.values = true := by
  decide +kernel
theorem c2648tlr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tlr.values = true := by
  decide +kernel
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2648tll c2648tlr (by decide +kernel) c2648tll_closed c2648tlr_closed
theorem c2648trl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648trl.values = true := by
  decide +kernel
theorem c2648trr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648trr.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2648trl c2648trr (by decide +kernel) c2648trl_closed c2648trr_closed
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 3712651217
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f080f300340300304302
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 3712667217
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f0803303cc0020c080c100c000100340c2
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 3712731277
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00830203f70fd00080c1c304c0c00c0c30000403d
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf03cf0f3003f3c23f0b0c23c080c20f08033
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 3712731477
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0b3023c0bc02000b0020c080fdc30403d000403030c0c3c03070fd
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cfc3cf03303cc00fff0b3c23f0bcc2c308cc20f08033
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 3731939217
noncomputable def c2653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0800e03cc03d00c0c010304302
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2653t⟩
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  decide +kernel
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 3712747217
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c23008302cc0803d00080c100c0001c307002
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfc3cc00fc03c033c0cf3c233083c23f080f3
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 3731955217
noncomputable def c2655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf43c1cf070c1cc040c133070013cc00010cc0030c0c0c30ccc0301
noncomputable def c2655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc2030b0c2cc08c020c08f0200083fdcff40fd0cf733dc3f7002
noncomputable def c2655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2655tll c2655tlr
noncomputable def c2655trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccf3303cc333c0ccc33cccf3cec3383cecc3b3c23f0830e0338033
noncomputable def c2655trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cf0f033cccf0c3f00f303cff30fcf3f3003f30f
noncomputable def c2655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2655trl c2655trr
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2655t⟩
theorem c2655tll_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tll.values = true := by
  decide +kernel
theorem c2655tlr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tlr.values = true := by
  decide +kernel
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2655tll c2655tlr (by decide +kernel) c2655tll_closed c2655tlr_closed
theorem c2655trl_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655trl.values = true := by
  decide +kernel
theorem c2655trr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655trr.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2655trl c2655trr (by decide +kernel) c2655trl_closed c2655trr_closed
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 3763955217
noncomputable def c2656tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f043c1cf040c10c07301c304001cfc0ff033c003003c30f00fc3001
noncomputable def c2656tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33080c2c30b30230083023c080020ff73fd03f703d0cf733dc3f7002
noncomputable def c2656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2656tll c2656tlr
noncomputable def c2656trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccf3303cc333c0ccc33cccf3fec3f83feccfb3c23f0833e03f8033
noncomputable def c2656trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cf0f033cccf0c3f00f303cff30fcf3f3003f30f
noncomputable def c2656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2656trl c2656trr
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2656t⟩
theorem c2656tll_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tll.values = true := by
  decide +kernel
theorem c2656tlr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tlr.values = true := by
  decide +kernel
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2656tll c2656tlr (by decide +kernel) c2656tll_closed c2656tlr_closed
theorem c2656trl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656trl.values = true := by
  decide +kernel
theorem c2656trr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656trr.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2656trl c2656trr (by decide +kernel) c2656trl_closed c2656trr_closed
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 4995843217
noncomputable def c2657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00380f30c0803003043c2
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2657t⟩
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  decide +kernel
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 4999043217
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf003803303cc30203080c100c000100083c2
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 5027859217
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc00f00f80c20f08033000800d033400100c0c300304302
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 5027867217
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03cc0cd00c0c300304302
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 5027875217
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0330f0803e03cc0020c080c100c0c3003340c2
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 5027891217
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc10033433f00ffc000c103cc030f0000c0303000cc03cf0
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c00f3033cc00cf000f8033e03f34030200f080f3e
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 5027899217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc2000080c0200c0800c1000c0303000c0400cd
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c000f00c3c033300f08003e000cc00f3
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 5027907217
noncomputable def c2664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03cc0cd00c0c300304302
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2664t⟩
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  decide +kernel
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 5027915217
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c000f00c3c0333000f80033003cc0cc200c0800c20033400300c0c000c10000803c2
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 5027939217
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f7c0100c0c30f0c00c1
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3e03cc03ef3f43020f08c3e
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 5027947217
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30f83c200fbc3ef3f40fd33f7c3000c0c300304302
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 5027955217
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c2c008302cc080fdc3f40c100c0c30c304002
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f0f3003cc0f00f80330f0b3c23f080f3
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 5027987217
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f0803e03cc0fd00c0c300304302
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 5031043217
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e03cc30200c0c0103043c2
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 15235843237
noncomputable def c2671tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300c30303f000c303003c000c
noncomputable def c2671tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf070c13304fcc33303cccf300c1
noncomputable def c2671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2671tll c2671tlr
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff3f3c3cc3f303ff30e3f0830e0f08302cc08f02cf080f3
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2671t⟩
theorem c2671tll_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tll.values = true := by
  decide +kernel
theorem c2671tlr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tlr.values = true := by
  decide +kernel
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2671tll c2671tlr (by decide +kernel) c2671tll_closed c2671tlr_closed
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 15239043237
noncomputable def c2672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20c380f30304cc100c30303030302
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2672t⟩
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  decide +kernel
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 15245443237
noncomputable def c2673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20c380f30304cc100c30303030302
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2673t⟩
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  decide +kernel
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 15251843237
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c0cc30cff0333c0c3f00c030c33033cc00c30000c0c030330c0c0f0
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc00f300c380f0e033cc3fc100c083cc10030430c10cf0403c2
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 15271043237
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20cf80f30304cc100c30303030302
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 15277443237
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbcc10c083c2f0300c100c30303030cc1
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf303fccfffff80f3fcf83fe3ff8cf3
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 15287043237
noncomputable def c2677tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0303f0cfc000cccc00f000c30300cc30f0
noncomputable def c2677tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cccf30fcc03330cc0c3330c3c30ccc
noncomputable def c2677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2677tll c2677tlr
noncomputable def c2677trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08f020f0b3c23f0430233043c1cf07302
noncomputable def c2677trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3f3ccf80f3c3cf3f3
noncomputable def c2677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2677trl c2677trr
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2677t⟩
theorem c2677tll_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tll.values = true := by
  decide +kernel
theorem c2677tlr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tlr.values = true := by
  decide +kernel
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2677tll c2677tlr (by decide +kernel) c2677tll_closed c2677tlr_closed
theorem c2677trl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677trl.values = true := by
  decide +kernel
theorem c2677trr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677trr.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2677trl c2677trr (by decide +kernel) c2677trl_closed c2677trr_closed
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 15293443237
noncomputable def c2678tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c2678tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133073cc3f300c1c330ccccc30f0c03303cc
noncomputable def c2678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2678tll c2678tlr
noncomputable def c2678trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e0ffb3c23f0833ecc08f02cf04fc10c083c2
noncomputable def c2678trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcf3f303cf0f333ccff3
noncomputable def c2678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2678trl c2678trr
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2678t⟩
theorem c2678tll_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tll.values = true := by
  decide +kernel
theorem c2678tlr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tlr.values = true := by
  decide +kernel
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2678tll c2678tlr (by decide +kernel) c2678tll_closed c2678tlr_closed
theorem c2678trl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trl.values = true := by
  decide +kernel
theorem c2678trr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trr.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2678trl c2678trr (by decide +kernel) c2678trl_closed c2678trr_closed
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 15232651257
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3302300830200080cdc3370020304001c00400c00c0c3030330c1
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fc0f3c3cf03f00cf3c23f08cc2030b0c20f0b033
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 15232691257
noncomputable def c2680tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330c0c033300c0cc303330000c3303000cc33330
noncomputable def c2680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0080ccd33334ccc100304c0c103304c0cd
noncomputable def c2680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c2680tll c2680tlr
noncomputable def c2680trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03300f0833c2ccf0830c200c083302ccc0b30c2
noncomputable def c2680trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fcc0ff033fcc03f303cc0cf3333cc00ff
noncomputable def c2680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c2680trl c2680trr
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2680t⟩
theorem c2680tll_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tll.values = true := by
  decide +kernel
theorem c2680tlr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tlr.values = true := by
  decide +kernel
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c2680tll c2680tlr (by decide +kernel) c2680tll_closed c2680tlr_closed
theorem c2680trl_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680trl.values = true := by
  decide +kernel
theorem c2680trr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680trr.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c2680trl c2680trr (by decide +kernel) c2680trl_closed c2680trr_closed
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 2) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 15232707257
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc080cdc334c02c0040c100c0c3030330c1
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f3c0fc0ff3f0b03333083c2cf080f3
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 15232755257
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3302f008302f3f70fd33f4c02c3070010307c3000c0c3030300fd
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fff0fc0ffc0fc0f3c3ccc3fff0b3c23f0bcc2fc08cc20f0b033
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 15232771257
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff4c03d303f400c10ff30c00103f0430cc0ffc0300c0cfc00030cc0c030f003fc033cc
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc00ff00ffc0ff3003cc03f3300fc0fc20c30803c200c080ffd33ff4300203c08c033
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 15232787257
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc080fdc3f4c02c0040c100c0c3030330c1
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f3c0fc0ff3f0b03333083c2cf080f3
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 15232651277
noncomputable def c2685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c334002c0080c1c30400c00c0c3030300cd
noncomputable def c2685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cc03fcf08fc2030b0c20f08033
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2685t⟩
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tl.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tr.values = true := by
  decide +kernel
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 15232659277
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00830203370cd00080c1c304c0c00c0c30000400d
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03cf0f300ff3c23f0b0c23c080c20f08033
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 15232675277
noncomputable def c2687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0cdc00830203070c100c0c3030300cd
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f300fc0ff3f08033c3083c2cf080f3
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2687t⟩
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 15232707277
noncomputable def c2688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0cdc00830203070c100c0c3030300cd
noncomputable def c2688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f300fc0ff3f08033c3083c2cf080f3
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2688t⟩
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tl.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tr.values = true := by
  decide +kernel
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 15232731277
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0fdc00830203070c100c0c3030300fd
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f300fc0ff3f08033c3083c2cf080f3
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 15232755277
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc08f02c008cfdf3f430203f40c1c307c3000c0c3030330fd
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30ff0f300ffc3f00ccfc2ff083c2030b0c2cf080f3
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 15232787277
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b0fdc00830203070c100c0c3030300fd
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f300fc0ff3f08033c3083c2cf080f3
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 15232691297
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30203334cccd03307330c00304c0cdcc03333300c0300330000c330300ccc0330c
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fcccff003fcccf3300fcc0ff303ccc033003cc33c2cc30803c2ccf080cf3
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 15232707297
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0cd0c0b30203070c100c0c3030300cd
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3cf03f03ff0330f0b3c23f080f3
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 15232771297
noncomputable def c2694tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300c0ffc33ff00c03333f0000c330300cfc00ff0
noncomputable def c2694tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400c103f043fcccc33033ccccf333fcc
noncomputable def c2694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c2694tll c2694tlr
noncomputable def c2694trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf300f080fc2300cc30c233ff4030203c0b30c2
noncomputable def c2694trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff03fccc03f003fc03ff
noncomputable def c2694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2694trl c2694trr
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2694t⟩
theorem c2694tll_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tll.values = true := by
  decide +kernel
theorem c2694tlr_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tlr.values = true := by
  decide +kernel
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c2694tll c2694tlr (by decide +kernel) c2694tll_closed c2694tlr_closed
theorem c2694trl_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694trl.values = true := by
  decide +kernel
theorem c2694trr_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694trr.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2694trl c2694trr (by decide +kernel) c2694trl_closed c2694trr_closed
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 15232787297
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0b0fd0c0b30203070c100c0c3030300fd
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3cf03f03ff0330f0b3c23f080f3
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 15232643337
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203cc0c100c000c3030302
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 15235843377
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e03cc30200c0c0c03043c2
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 15251843377
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc00e03cc30200c0c0c03043c2
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 15271043377
noncomputable def c2699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0803e03cc0c100c0c0c3004302
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2699t⟩
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  decide +kernel
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 15283843377
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc33e0f0803e03cc3c13f300c13c3003003c0c0c3330302
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 15287043377
noncomputable def c2701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e03cc30200c0c0c03043c2
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2701t⟩
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  decide +kernel
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 15293443377
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e03cc30200c0c0c03043c2
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 15232691437
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0cfc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3020f083f33f37ccd0f340c13ff3ffc3337fcd
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 15232699437
noncomputable def c2704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034301030400d3ff3ffcfcf0cfcf3f0001
noncomputable def c2704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2704tll c2704tlr
noncomputable def c2704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x83cd3f37fcd0334ccd0c34f0dfc37ccd
noncomputable def c2704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0ccc0f303083c200cc3f3
noncomputable def c2704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2704trl c2704trr
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704tll_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tll.values = true := by
  decide +kernel
theorem c2704tlr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tlr.values = true := by
  decide +kernel
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2704tll c2704tlr (by decide +kernel) c2704tll_closed c2704tlr_closed
theorem c2704trl_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704trl.values = true := by
  decide +kernel
theorem c2704trr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704trr.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2704trl c2704trr (by decide +kernel) c2704trl_closed c2704trr_closed
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
