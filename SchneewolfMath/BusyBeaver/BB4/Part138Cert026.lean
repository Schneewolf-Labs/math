import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c2453M : Machine 4 := unpackMachine4 2047043457
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3203070c10ccbc3c300703c00c003c30f3c01
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3cc0cfc33c0f3c3ccc3e00fb03ef0f8cf3
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 4607043457
noncomputable def c2454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333ccf3f0f80f3f3cf03e0cc803ef00403030f3c3c0304c3e
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2454t⟩
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  decide +kernel
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 8447043457
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc13307f3cf007f01f0f033c00c033030f0f3c
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0f333cc0cf0cf8f3e0cc8c3ef0fbf3e
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 11007043457
noncomputable def c2456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbf010307cc13cf3f3c00c0c3cf0f3c01
noncomputable def c2456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cc0cf333ff3ef0f833e3cf80f3
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2456t⟩
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  decide +kernel
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 14847043457
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0f8cf303fc0c10ccbc3c00c0c3cf004c3e
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 17407043457
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3e33cc0ff030433200c3c3cf004c3e
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 706251477
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370c13337c3c00c3c30c0f00c1
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf32f0c8332cccbf32
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 706259477
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3337ccd00040c100c3c30f0f30c1
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf32f0c8332cccbf32
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 709467477
noncomputable def c2461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff32ccc8f32c03bc323337ccd0304030f0c3c3cc304332
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2461t⟩
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  decide +kernel
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 712667477
noncomputable def c2462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf33403200040c100c3c30f0f30c1
noncomputable def c2462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cff320ccb3323ccb00e
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2462t⟩
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  decide +kernel
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 715867477
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd00c80c100c3c30f0f30c1
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cf00eccc8f32fcc8c33
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 719067477
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0f00c100c0c30f0c30c1
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc033f0cccf3fcc800e0ccb3323ccb00e
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 725467477
noncomputable def c2465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf3003bc320ccb00e33340c10337c3000c0c30f0f3ccd
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2465t⟩
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  decide +kernel
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 728667477
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdf034ccdc0370c10034c0df0070013007c3c00c3c3000040c1
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f03b00e3038c33fccb3323ccbc32c0c8c320cc800e
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 731867477
noncomputable def c2467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332c038ccdf337c3c00c3c300304c32
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  decide +kernel
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 735067477
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf30ccb00e30ccccdf337c3c00c3c300307c32
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 741467477
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0f00c100c0c30f0c30c1
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3c0fbc3333cff320ccb3323cc803e
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 744667477
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c304ccdf334c0100c3c30f0f00c1
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cc03eccc8f32fccb03e
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 747867477
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340c100c3c30f0f30c1
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff320ccb3323ccb03e
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 751067477
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340c100c3c30f0f30c1
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cf03eccc8f32fcc8c33
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 757467477
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3343c13337ffcf3f0ffc0307c3c3fc3ff0f3c0030f0c0cf00fc0cfc
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f0cccf3cffbcfe0ffbffe03fb03ef0fbc323f37fcd0ccb0fe
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 767067477
noncomputable def c2474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30ccb03ef0ccccdf337c3c00c3c300307c32
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2474t⟩
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  decide +kernel
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 1986275477
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccf3f3cff32ccc8f32f0cfc323337ccd0304030f0c3c3cc304332
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 3266275477
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8ccdf33403200040c100c3c30f0f30c1
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0cccf3f3cff320ccb3323cc8c33
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 4546275477
noncomputable def c2477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd00c80c100c3c30f0f30c1
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccf3f3ccc33ccc8f32fccbc33
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2477t⟩
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 5826275477
noncomputable def c2478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0f00c100c0c30f0c30c1
noncomputable def c2478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf3f3cc00ffcc80330ccb3323ccbc33
noncomputable def c2478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2478tl c2478tr
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2478t⟩
theorem c2478tl_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tl.values = true := by
  decide +kernel
theorem c2478tr_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478tr.values = true := by
  decide +kernel
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2478tl c2478tr (by decide +kernel) c2478tl_closed c2478tr_closed
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 8386275477
noncomputable def c2479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00ff0cfc320cc8cf333340c10337c3000c0c30f0f3ccd
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2479t⟩
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  decide +kernel
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 10946275477
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cf00ff0c8332f0ccccdf337c3c00c3c300304c32
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 12226275477
noncomputable def c2481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cf00f0cc8c33f0ccccdf337c3c00c3c300307c32
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2481t⟩
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  decide +kernel
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 14786275477
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0f00c100c0c30f0c30c1
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33cfcf300fff320ccb3323ccbc33
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 17346275477
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340c100c3c30f0f30c1
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cff320ccb3323ccbc33
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 18626275477
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340c100c3c30f0f30c1
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3ccc33ccc8f32fccbc33
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 25026275477
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cf03f0ccbc3333ccccdf337c3c00c3c300307c32
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 3266291477
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfcf3001030433c00c3c30f0f0f3c
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3333cccf230cbc320ccbcf2
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 4546291477
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33703203070c1333733c3cf3c3c00c3c300cf3f3c
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f03cc33f0cccf3fcc8cf20ccb3323ccbcf2
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 5826291477
noncomputable def c2488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0f03c00cf3c33c3ccc3f330000c33030fc0c3303c
noncomputable def c2488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3343ccdcf334fccdf0334f0cd3ccf3f33c00307f0cd
noncomputable def c2488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c2488tll c2488tlr
noncomputable def c2488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c83cf2cf3c8fcf2cc3c8f0f2fc0c803320c3cbf0f2
noncomputable def c2488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f3c03ff00f3cc3fccf3fc0cfc0f30c3cc3cf3
noncomputable def c2488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c2488trl c2488trr
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2488t⟩
theorem c2488tll_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tll.values = true := by
  decide +kernel
theorem c2488tlr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tlr.values = true := by
  decide +kernel
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c2488tll c2488tlr (by decide +kernel) c2488tll_closed c2488tlr_closed
theorem c2488trl_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trl.values = true := by
  decide +kernel
theorem c2488trr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488trr.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c2488trl c2488trr (by decide +kernel) c2488trl_closed c2488trr_closed
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 2) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 8386291477
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c3c3030f033c
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3333cccf2f337c320ccbcf2
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 9666291477
noncomputable def c2490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034f3cfcf00c130f3c3c00c3c3000f033c
noncomputable def c2490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcf2f0cccf3f0c83323337ccd30c8cf2
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2490t⟩
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  decide +kernel
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 12226291477
noncomputable def c2491tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f0333cfc0f3fcf03c0f0fc3cfccc3fc3000cc3f030000c030300f0c3f0f0
noncomputable def c2491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cdfcf34fccd3c337f0cdff33400c103304ff3cfccf03f3cffcf000cd
noncomputable def c2491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c2491tll c2491tlr
noncomputable def c2491trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcccc30f3fc0cff3f2000cffc33ff3cbf0f23f3cbf332ff0c803323c3c8f3f2
noncomputable def c2491trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cfff33cf30f3f03ffc0ffcc3cf00ffc03c000f0f3cffcf30c03c3c0f
noncomputable def c2491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c2491trl c2491trr
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xfcf0c0), c2491t⟩
theorem c2491tll_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tll.values = true := by
  decide +kernel
theorem c2491tlr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tlr.values = true := by
  decide +kernel
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c2491tll c2491tlr (by decide +kernel) c2491tll_closed c2491tlr_closed
theorem c2491trl_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trl.values = true := by
  decide +kernel
theorem c2491trr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491trr.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c2491trl c2491trr (by decide +kernel) c2491trl_closed c2491trr_closed
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 2) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 14786291477
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3333cccf2f0c8332f3c8ccdfcf00c10cf0030f0c3c3c3cf3ccd
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 17346291477
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3333cccf2f0c8332f3c8ccdfcf00c10cf0030f0c3c3c3cf3ccd
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 18626291477
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3333cccf2f0c8332f3c8ccdfcf00c10cf0030f0c3c3c3cf3ccd
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 22466291477
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3333cccf2f0c8332f3c8ccdfcf00c10cf0030f0c3c3c3cf3ccd
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 706299477
noncomputable def c2496tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x523491d7ace000e894ef5807491d0000ca48804000469220100012652474077c9948c801df48d2320077800058c00000000601674800018001de01d23200000003201
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeca49e4c003c6927937ace000120c0038003793000e3a49e4cef5800038200000190e08003b291a3d000f49328f40038e91a3d000f1a468f40005244382
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32093316653) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa469265003a469265243a4a348b2911d2349300018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c2496t⟩
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tl.values = true := by
  decide +kernel
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32093316653) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 709507477
noncomputable def c2497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f33f0c0f3c3c03c30f000c3030f0c03f0
noncomputable def c2497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33373c13f07fc13307cc1fff00c1c3043c1
noncomputable def c2497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2497tll c2497tlr
noncomputable def c2497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc38c0ef03830eccc8f3230cbc320ccbf32
noncomputable def c2497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bfcefc38ccef33bc33
noncomputable def c2497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2497trl c2497trr
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2497t⟩
theorem c2497tll_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tll.values = true := by
  decide +kernel
theorem c2497tlr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tlr.values = true := by
  decide +kernel
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2497tll c2497tlr (by decide +kernel) c2497tll_closed c2497tlr_closed
theorem c2497trl_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497trl.values = true := by
  decide +kernel
theorem c2497trr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497trr.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2497trl c2497trr (by decide +kernel) c2497trl_closed c2497trr_closed
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 712707477
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340c100c3c30f0f30c1
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf0e3ccbf320c3bf0e
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 719107477
noncomputable def c2499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8ccdf337c32f0f00c100c3c3030f30c1
noncomputable def c2499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf33c3bf0efcc830ecc3bc33
noncomputable def c2499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2499tl c2499tr
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2499t⟩
theorem c2499tl_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tl.values = true := by
  decide +kernel
theorem c2499tr_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499tr.values = true := by
  decide +kernel
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2499tl c2499tr (by decide +kernel) c2499tl_closed c2499tr_closed
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 725507477
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334fc3cff0f000c1fc0f00c3c000c3f0303c0f03c3c
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cff30efc0cc30f3fccc8330e00cc833323ccc8f30e
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 728707477
noncomputable def c2501tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe3c5f0f4003df17c3d7ace000f0940005f142010001466a4740778f1462d01e38a32fa0077b2f8bd001df8be2f40077800058c00000000601674800018001de01e2f400000003201
noncomputable def c2501tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3df14793000f466a32c0038003793000f8a334f9eb38000483000e3c51e4cef58078a1e0000cbe287800062843823bd60000e0800000643820000cd48e0800062f8a1e
noncomputable def c2501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025080389) c2501tl c2501tr
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa3358be197c0078be2e3c5e8cbdf141e298a300018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c2501t⟩
theorem c2501tl_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tl.values = true := by
  decide +kernel
theorem c2501tr_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501tr.values = true := by
  decide +kernel
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 2) c2501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025080389) c2501tl c2501tr (by decide +kernel) c2501tl_closed c2501tr_closed
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 731907477
noncomputable def c2502tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x190e08003c995c5d3bd60000e08003d631c5d7ace000f094003c631c5d000ecac717407be24cae801eecac638007bc9958e001ef18c6380000000018059d20000600077800058c01ef58c63800000003201
noncomputable def c2502tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3c99abcb000f58e2f2c003b2b8bcb000e000de4c003e24cd3e7ace000120c003c638bcb0001266a478000563891e0000cae2478ef5807891e00015c48e080003352382000118e24780778f1262e
noncomputable def c2502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74523522) c2502tl c2502tr
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x499a657158e231c0078932a3c49958d6318c6389300018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c2502t⟩
theorem c2502tl_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tl.values = true := by
  decide +kernel
theorem c2502tr_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502tr.values = true := by
  decide +kernel
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 2) c2502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74523522) c2502tl c2502tr (by decide +kernel) c2502tl_closed c2502tr_closed
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 741507477
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f340c1f3f3ffc3334ff0ffc0cf000c3c30f3c3c3c
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3f3fbffef0cc33e3cf8332ff37c32f0fbf3e
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 744707477
noncomputable def c2504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3fcfbc330cfbc320cc8f3e3334cc1f307c3c00c3c300307ccd
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2504t⟩
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  decide +kernel
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 751107477
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c8ccdf337c3c00c3c300304332
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 757507477
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304fcfcff3f00cfc000c3f0303c0f03cfc
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff33efc0cc333efc337f03200cc8f33e
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 2) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 3266315477
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340c100c3c30f0f30c1
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ccf33ccbf32f0cfcf3
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 4546315477
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f32c0cbc320ccb0c13337c3c00c3c300307ccd
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0f0c3f30ff0cccf303cb0f230cfcf3
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 5826315477
noncomputable def c2509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8ccdf337c32f0f00c100c3c3030f30c1
noncomputable def c2509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc3cccf3fccbc3303cfcf3
noncomputable def c2509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2509tl c2509tr
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2509t⟩
theorem c2509tl_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tl.values = true := by
  decide +kernel
theorem c2509tr_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509tr.values = true := by
  decide +kernel
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2509tl c2509tr (by decide +kernel) c2509tl_closed c2509tr_closed
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 8386315477
noncomputable def c2510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334fc3cff0f000c1fc0f00c3c000c3f0303c0f03c3c
noncomputable def c2510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3cf0f3fc3cc330ffcccbf03300cc833323ccc830f3
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2510t⟩
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tl.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tr.values = true := by
  decide +kernel
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 9666315477
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1eb38003b25000118c6c94004b3118d80000000c804000519891d00134662320004c6318d800000000601674800018001de0001630004e2318d8
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef58076a1f000f6a330fc0004636483000188d920c003800379300000190e09eb380004830000cc46c940778ed462d3bd60000e080003312483
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102964005) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x519800ec3b51988e2318c636a300018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102964005) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 12226315477
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6631a2500016cc6895eb38003a250012cb663400000003201000118c6894004c6318d0001398c6340077800058c0000000060167480001800013265b320004db318d0
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de3a498bc003d24cb3f000e000de4cef5807491f0001265a47c0004634483000198d120deb380004833bd60000e0800000643820000cb4920c0005b34483
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53320229) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x196cc99600e83a4ad98e6318c6349300018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 2) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53320229) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 14786315477
noncomputable def c2513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf37f0cd0cf3400c1fffc0f03c3c3343ff03cfc3f3f0fc3c00030fc0c0f0f00cfc0fff0
noncomputable def c2513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfff33f0ccfcf33f03cfc0f3300ccbf033fff340fcd0ff34ffcdfc0c830f3
noncomputable def c2513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2513tl c2513tr
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2513t⟩
theorem c2513tl_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tl.values = true := by
  decide +kernel
theorem c2513tr_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513tr.values = true := by
  decide +kernel
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 2) c2513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2513tl c2513tr (by decide +kernel) c2513tl_closed c2513tr_closed
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 17346315477
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccf3f3cbc33f0fc332f337c320304030f0c3c3c3334cf2
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 18626315477
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3cfc3333cc33ff0c8ccdf337c3c00c3c300304332
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 22466315477
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3343ccd3f337f0cd03304f0cd03334f33c0ffc0f03c0f3c00030fc0c030f00cfc000c1
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33ffc0fc30f30f3cc033f00ccffcf2fc0cc033203f37f032fc3c80f33
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 2) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 706331477
noncomputable def c2517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc320ccbc330304cfd00c3c30f0f3cfd
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2517t⟩
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  decide +kernel
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 709539477
noncomputable def c2518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f33f0c0f3c3c03c30f000c3030f0c03f0
noncomputable def c2518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc1f0f43c1cf04fc1c304cc1fff3c010307cc1
noncomputable def c2518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2518tll c2518tlr
noncomputable def c2518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3bf32303bc0e0ccb332f3f4c32f0c8f32
noncomputable def c2518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bfcefc38ccef33bc33
noncomputable def c2518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2518trl c2518trr
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2518t⟩
theorem c2518tll_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tll.values = true := by
  decide +kernel
theorem c2518tlr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tlr.values = true := by
  decide +kernel
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2518tll c2518tlr (by decide +kernel) c2518tll_closed c2518tlr_closed
theorem c2518trl_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518trl.values = true := by
  decide +kernel
theorem c2518trr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518trr.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2518trl c2518trr (by decide +kernel) c2518trl_closed c2518trr_closed
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 1) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 712739477
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc0ef0cc33230cbc323038cfd0307c3dc004030f0c3c3cf007cfd
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 715939477
noncomputable def c2520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbc3d33f7cfdf0040c100c3c30f0f30c1
noncomputable def c2520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c2520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2520tl c2520tr
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2520t⟩
theorem c2520tl_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tl.values = true := by
  decide +kernel
theorem c2520tr_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520tr.values = true := by
  decide +kernel
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2520tl c2520tr (by decide +kernel) c2520tl_closed c2520tr_closed
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 719139477
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010307c3000c0c30f0f30c1
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc0ec0cfc333ccbf32f0c8332ccc8c0e
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 725539477
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c010304c3c00c3c3000f3c3c
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc0ef0cc332f3f4c32f0c8c0e
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 728739477
noncomputable def c2523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40c100f4c3d0004c0100c3c30f0f3c01
noncomputable def c2523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc0e30cfc330cc800ef3f4032f0c8c0e
noncomputable def c2523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2523tl c2523tr
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2523t⟩
theorem c2523tl_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tl.values = true := by
  decide +kernel
theorem c2523tr_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523tr.values = true := by
  decide +kernel
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2523tl c2523tr (by decide +kernel) c2523tl_closed c2523tr_closed
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
noncomputable def c2524M : Machine 4 := unpackMachine4 731939477
noncomputable def c2524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c0100c3c30f0f00c1
noncomputable def c2524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccc0ef0c8332003bc0e
noncomputable def c2524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2524tl c2524tr
noncomputable def c2524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2524t⟩
theorem c2524tl_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tl.values = true := by
  decide +kernel
theorem c2524tr_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524tr.values = true := by
  decide +kernel
theorem c2524t_closed : every (GhostNGram.checkLocal c2524M c2524S 1) c2524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2524tl c2524tr (by decide +kernel) c2524tl_closed c2524tr_closed
noncomputable def c2524 : VerifiedNonhalting4 := ⟨c2524M,
  GhostNGram.check_neverHalts c2524M c2524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2524t_closed)⟩
noncomputable def c2525M : Machine 4 := unpackMachine4 741539477
noncomputable def c2525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c2525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2525t⟩
theorem c2525t_closed : every (GhostNGram.checkLocal c2525M c2525S 1) c2525t.values = true := by
  decide +kernel
noncomputable def c2525 : VerifiedNonhalting4 := ⟨c2525M,
  GhostNGram.check_neverHalts c2525M c2525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2525t_closed)⟩
noncomputable def c2526M : Machine 4 := unpackMachine4 744739477
noncomputable def c2526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2526t⟩
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 1) c2526t.values = true := by
  decide +kernel
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 747939477
noncomputable def c2527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2527t⟩
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  decide +kernel
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 751139477
noncomputable def c2528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf330fbc320ccbc3e33f40c1f0f7c3c00c3c30f007cfd
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2528t⟩
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 1) c2528t.values = true := by
  decide +kernel
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 757539477
noncomputable def c2529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cfcf0040fc00c3c30f0f0cfc
noncomputable def c2529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfc3ef0cc33233f7cfdf0c8c3e
noncomputable def c2529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2529tl c2529tr
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529tl_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tl.values = true := by
  decide +kernel
theorem c2529tr_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529tr.values = true := by
  decide +kernel
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2529tl c2529tr (by decide +kernel) c2529tl_closed c2529tr_closed
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 760739477
noncomputable def c2530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfc3ef0cc332f3f7c3230f80fd30f7c3df004030f0c3c3c0304cfd
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2530t⟩
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  decide +kernel
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 709547477
noncomputable def c2531tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcf3f33f0c0f3c3c03c30f000c3030f0c03f0
noncomputable def c2531tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f73c13f07fc13307cc1fff00c1c3043c1
noncomputable def c2531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2531tll c2531tlr
noncomputable def c2531trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc38c0ef03830eccc8f3230cbc320ccbf32
noncomputable def c2531trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff33f3bfcefc38ccef33bc33
noncomputable def c2531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2531trl c2531trr
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2531t⟩
theorem c2531tll_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tll.values = true := by
  decide +kernel
theorem c2531tlr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tlr.values = true := by
  decide +kernel
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2531tll c2531tlr (by decide +kernel) c2531tll_closed c2531tlr_closed
theorem c2531trl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531trl.values = true := by
  decide +kernel
theorem c2531trr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531trr.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2531trl c2531trr (by decide +kernel) c2531trl_closed c2531trr_closed
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 712747477
noncomputable def c2532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc33230cbc32f0380c133f7c3c00c3c30c007cfd
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2532t⟩
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  decide +kernel
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 715947477
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80c100c3c30f0f30c1
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cfc0eccc8f32fcc8c33
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 719147477
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0f00c100c0c30f0c30c1
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf033f0cccf3fcc8c0e0ccb3323ccbc0e
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 725547477
noncomputable def c2535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cccf3f0c8332f0380c133f4c3c00c3c30f0f3cfd
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2535t⟩
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 1) c2535t.values = true := by
  decide +kernel
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 728747477
noncomputable def c2536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f038c3df0f7c3c00c3c300304cfd
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2536t⟩
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 1) c2536t.values = true := by
  decide +kernel
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 731947477
noncomputable def c2537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330cfc333038332003bc0e00c8cfdf3f7c3c00c3c300307c32
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2537t⟩
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 1) c2537t.values = true := by
  decide +kernel
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 741547477
noncomputable def c2538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc3e0304cfd00c3c30f0f3cfd
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2538t⟩
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 1) c2538t.values = true := by
  decide +kernel
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 744747477
noncomputable def c2539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333ccc3ef0c8332f0f80c133f7c3c00c3c30f007cfd
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2539t⟩
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 1) c2539t.values = true := by
  decide +kernel
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 747947477
noncomputable def c2540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc3e0304cfd00c3c30f0f3cfd
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2540t⟩
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 1) c2540t.values = true := by
  decide +kernel
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 751147477
noncomputable def c2541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc3e0304cfd00c3c30f0f3cfd
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2541t⟩
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 1) c2541t.values = true := by
  decide +kernel
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 757547477
noncomputable def c2542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cc332f3f7c32f0fbcfc0307c3c00c3c3033f0cfd
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2542t⟩
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  decide +kernel
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 760747477
noncomputable def c2543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333cfc320ccbc3e0304cfd00c3c30f0f3cfd
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2543t⟩
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  decide +kernel
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 3266355477
noncomputable def c2544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03c33230cbc32f0cc0c133f7c3c00c3c30c007cfd
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2544t⟩
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  decide +kernel
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 4546355477
noncomputable def c2545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfdc0c80c100c3c30f0f30c1
noncomputable def c2545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccc33ccc8f32fccbc33
noncomputable def c2545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2545tl c2545tr
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2545t⟩
theorem c2545tl_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tl.values = true := by
  decide +kernel
theorem c2545tr_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545tr.values = true := by
  decide +kernel
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2545tl c2545tr (by decide +kernel) c2545tl_closed c2545tr_closed
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 5826355477
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0f00c100c0c30f0c30c1
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0ffccb0330ccb3323ccbc33
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 8386355477
noncomputable def c2547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfc0ff0c8332f0cc0c133f4c3c00c3c30f0f3cfd
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2547t⟩
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 1) c2547t.values = true := by
  decide +kernel
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 9666355477
noncomputable def c2548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03c332f3f7c32f0ccc3df0f7c3c00c3c300304cfd
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2548t⟩
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 1) c2548t.values = true := by
  decide +kernel
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 12226355477
noncomputable def c2549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc330cc803333cfcfd03f4cfdf0f003030c3c300307c32
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2549t⟩
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 1) c2549t.values = true := by
  decide +kernel
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 14786355477
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0ffc320ccbc330304cfd00c3c30f0f3cfd
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 1) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 17346355477
noncomputable def c2551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0ffc320ccbc330304cfd00c3c30f0f3cfd
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2551t⟩
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 1) c2551t.values = true := by
  decide +kernel
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 18626355477
noncomputable def c2552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0ffc320ccbc330304cfd00c3c30f0f3cfd
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2552t⟩
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  decide +kernel
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 22466355477
noncomputable def c2553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f0ffc320ccbc330304cfd00c3c30f0f3cfd
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2553t⟩
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  decide +kernel
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 709571477
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f4ffcfff00c1f0f03fc00c3c30c0f33fc
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccccef33bc33ccc8f3230cbc320ccbf32
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 712771477
noncomputable def c2555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc3cf000c3c3033c03f0
noncomputable def c2555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f43c1c0f70010ff0ffcfff00c1
noncomputable def c2555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2555tll c2555tlr
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfc3333ccfce333bcceff3833230cbc323ff7cfd0ff73fdfff7c0e
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2555t⟩
theorem c2555tll_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tll.values = true := by
  decide +kernel
theorem c2555tlr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tlr.values = true := by
  decide +kernel
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2555tll c2555tlr (by decide +kernel) c2555tll_closed c2555tlr_closed
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 715971477
noncomputable def c2556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403203070c133f73fc3ff3c3c00c3c300ff3ffc
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfcce30cfc33fccb00e0ccb3323cc8cce
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2556t⟩
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tl.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 728771477
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf1580727d501e32949eb40788e527b50001278c804003ca4fbc40000000c8062b38003ca53c5601e6a70078ca4f58c0001293ea700004a4f18000000000601674800018001e200016300788e4f6ac
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3c9e38938ace000120c003800389301ef294a4f8f15ca5293e002b294a4fa2ba8003966002a394a4f8f16807293e3c56394a4f80000064382000f2949f74f1580003820000f190e0807b8e5293e
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77932501) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x129487290072949f278c0018000), (unpackWindows 5 3 5 0xf13c57159c0038000), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77932501) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 731971477
noncomputable def c2558tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f2cbdef000005efb99c01f2c65ef00ef5807b99c00000000601674800018001de000163000032fb99c
noncomputable def c2558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190e08003def7de53bd60000e08003b197de501f30632fc000000032017ace000f694003b2f7de5
noncomputable def c2558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33519795136) c2558tll c2558tlr
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xec67334c003b2f0cb3000f7bc32cdeb380004830026cbde1b8009def786e000e000de4deb9800386e0000cbc19380005ef064e000f06338f800033943820000c6728780778e0c62e3bd601c1938009b19786e
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98616194) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc672f7bb2f7632f7bc197800701c1906300018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c2558t⟩
theorem c2558tll_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tll.values = true := by
  decide +kernel
theorem c2558tlr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tlr.values = true := by
  decide +kernel
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33519795136) c2558tll c2558tlr (by decide +kernel) c2558tll_closed c2558tlr_closed
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98616194) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 741571477
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f3fbc330ccbcfdf0c8cfe0304ffcfff3c3c00c3c300ff0cfd
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 744771477
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304ffcfff3c0133f3cfc00c3c30f0f03fc
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cccfef3fbc330cc8c3e33f7cfdf0cbc3e
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 747971477
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cfcfef0cfc3ef0c833233f8cfdfff00c10ff0030f0c3c3c3ff3cfd
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 757571477
noncomputable def c2562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3f3fbc330ccbcfdf0c8cfe0304ffcfff3c3c00c3c300ff0cfd
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2562t⟩
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  decide +kernel
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 760771477
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f07cfc0ff03f000c3c30f0f0ffc
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33ffbffef0cfc3e33fbc323ff7ffd0ccbcfe
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 709579477
noncomputable def c2564tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f33fcc0f3c3cc3f30f00fc3c3000c303003c33f0
noncomputable def c2564tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff4fc1ff04cfdf3043c103070c133073c1
noncomputable def c2564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2564tll c2564tlr
noncomputable def c2564trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c38f32fcc8c0ef0c83323ff7ffd30cb332
noncomputable def c2564trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3f338fce3c3bf0e333bfce
noncomputable def c2564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c2564trl c2564trr
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2564t⟩
theorem c2564tll_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tll.values = true := by
  decide +kernel
theorem c2564tlr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tlr.values = true := by
  decide +kernel
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2564tll c2564tlr (by decide +kernel) c2564tll_closed c2564tlr_closed
theorem c2564trl_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564trl.values = true := by
  decide +kernel
theorem c2564trr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564trr.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c2564trl c2564trr (by decide +kernel) c2564trl_closed c2564trr_closed
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 1) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 712779477
noncomputable def c2565tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c0040c1c307cfc00c3c30f0f3ffc
noncomputable def c2565tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f7fc10f073c13f0703d
noncomputable def c2565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c2565tll c2565tlr
noncomputable def c2565trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e3ccbf32f03bc323ff7ffd30c8332
noncomputable def c2565trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcfc33fc3bcceff38cf3
noncomputable def c2565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2565trl c2565trr
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2565t⟩
theorem c2565tll_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tll.values = true := by
  decide +kernel
theorem c2565tlr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tlr.values = true := by
  decide +kernel
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c2565tll c2565tlr (by decide +kernel) c2565tll_closed c2565tlr_closed
theorem c2565trl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565trl.values = true := by
  decide +kernel
theorem c2565trr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565trr.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2565trl c2565trr (by decide +kernel) c2565trl_closed c2565trr_closed
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 715979477
noncomputable def c2566tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2946007db9d3c5601f6e76746007db9d0000000c8067b8ddfd9dca6e377f67700003fb7201a6e201f6770078807d9dc9ee201f6771874800018000000000601674800018001e20001630078ddfd9dc
noncomputable def c2566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ce8000183a94a000060e00000190e0a7460000382a5180000e0800076e4382000fdbbfb1674a0fb7c31a5283edf0c40788fb77ad8ace000fa968c38003ea58ce83edf0c4f158000382
noncomputable def c2566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98556829) c2566tll c2566tlr
noncomputable def c2566trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c66000e9db7198003a769d2977f697a74a007da5ea52801f697a94a5dfda5e9d29dbe374b719f6f8dd28ce9dbe374a94a3fb7a3ea5283ede8fa33a3fb7a3e3c67dbe374a94a76f8dd2
noncomputable def c2566trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9d36fede38e94dbfb78e3a5363ede38e33d8fb78e39d363ede38e33dbfb78e3000e3ede24e8c38000483000e000e24e94a76efa763c67dbbe9db719f6efa768ace000120c003bfb7893
noncomputable def c2566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837362784886) c2566trl c2566trr
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420767423038) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x177f403ebfb71f6fdbbc0018000), (unpackWindows 18 3 5 0x294dce9b8cf74a5274a4674dc6678ce9b8cf7101e34a327461e2ba30f159c0038000), c2566t⟩
theorem c2566tll_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tll.values = true := by
  decide +kernel
theorem c2566tlr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tlr.values = true := by
  decide +kernel
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98556829) c2566tll c2566tlr (by decide +kernel) c2566tll_closed c2566tlr_closed
theorem c2566trl_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566trl.values = true := by
  decide +kernel
theorem c2566trr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566trr.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837362784886) c2566trl c2566trr (by decide +kernel) c2566trl_closed c2566trr_closed
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420767423038) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 728779477
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b64dbbd01de3bd5ab40038e4dbbd000156dea74ef58077a9d000126dea75eb38003ba50000000c804077c9b78d401df56de350077800058c00000000601674800018001de01de35000036f5201
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe3bd5e4c003b6f57937ace000120cef8b64d95e3be37ab657800380037933be2000e578000006438200017a90e08077d5b26c501de01c9b14077c9b26c53bd60000e08ef88e4d95e
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038801853) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x55b7936e01ddb7a8ef5ab6526c80395ead6c9a39340018000), (unpackWindows 5 3 5 0xef3bd6f59c0038000), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038801853) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 731979477
noncomputable def c2568tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1dd6d439b8000744e6df4d7001dd0d439b8000774d50e6e0001d10037d35c0000000000c00b1c9000003000074400002c3001d15cd7d35c
noncomputable def c2568tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x750e6df7544b1c00037c9401d10df5cd2d0001df5cd7d1400005cd7d71d00000d7d7100400006df5c4011d12c00df5c74000039b7d71d
noncomputable def c2568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c2568tll c2568tlr
noncomputable def c2568trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1d15cd50e4e0001cd50e811800076d43a0460074400d43938000050e8181e0000000c41c0800007d71070200000e8181c0800070d43a046
noncomputable def c2568trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x750e81d630001c37d7444c000735f5d1130001db7d7444d12c7000009031d14c000351f874537d73547e1d14d439b51f800070000d113
noncomputable def c2568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1998127959630) c2568trl c2568trr
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127865471371010) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0x143a039b7d735f0037d439b6df5cd7d70df5ce6d45cd5000d46d438d50e0d439f5cd0000c0000), (unpackWindows 5 3 6 0x1d11d12d12c70001c0000), c2568t⟩
theorem c2568tll_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tll.values = true := by
  decide +kernel
theorem c2568tlr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tlr.values = true := by
  decide +kernel
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c2568tll c2568tlr (by decide +kernel) c2568tll_closed c2568tlr_closed
theorem c2568trl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568trl.values = true := by
  decide +kernel
theorem c2568trr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568trr.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1998127959630) c2568trl c2568trr (by decide +kernel) c2568trl_closed c2568trr_closed
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127865471371010) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 741579477
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c133f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fffbc3333cfc3efff7c320ccbcfe
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 1) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 744779477
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40c10f07c3df3f3ffc00c3c30f0f3c01
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcfcfefffbc330cc8c3e3ff7ffdf0cbc3e
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 747979477
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c133f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fffbc3333cfc3efff7c320ccbcfe
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 757579477
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03043c133f3cfc00c3c30f0f0ffc
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfffef0cccf30ccbc3e3ff7ffdf0cbcfe
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 760779477
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c133f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fffbc3333cfc3efff7c320ccbcfe
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 709587477
noncomputable def c2574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f3cfcc0f3c3c03f30f00fc3c3000c303003c33f0
noncomputable def c2574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc133f43c1cf04fc1c304cc1cff3ffc0307cc1
noncomputable def c2574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2574tll c2574tlr
noncomputable def c2574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e3c38c0ef03830eccc8f3230cbc320ccbf32
noncomputable def c2574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf3cf38fce333bcce0f3bfce
noncomputable def c2574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2574trl c2574trr
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574tll_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tll.values = true := by
  decide +kernel
theorem c2574tlr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tlr.values = true := by
  decide +kernel
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2574tll c2574tlr (by decide +kernel) c2574tll_closed c2574tlr_closed
theorem c2574trl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574trl.values = true := by
  decide +kernel
theorem c2574trr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574trr.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2574trl c2574trr (by decide +kernel) c2574trl_closed c2574trr_closed
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 715987477
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3200cbc320ccb0c133f7c3c00c3c300307cfd
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cffce30cfc330f3b3ce00380cec338fce
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
