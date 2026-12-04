import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part045
noncomputable def c0M : Machine 4 := unpackMachine4 8256748407
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c03d0000c0000c4c02
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 10816748407
noncomputable def c1t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c003c00cc0300f40020000c0000c4c02
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1t⟩
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  decide +kernel
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 21056748407
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc00cc023308c0300f40310cc40c00000c00330033d
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 22336748447
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f1300c7c031003c4f00cfc03330000000030000c0300031
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f0c00f3003000fc3002cc008c03dfc3c4003df00f4c003
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 2) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 22336748467
noncomputable def c4t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f0c00b00033000c00f1000f4300c000003000000c4c002
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c4t⟩
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 2) c4t.values = true := by
  decide +kernel
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 22336748487
noncomputable def c5t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc02c00cc0300c40f10000c00303003d
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c5t⟩
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  decide +kernel
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 22336748527
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc03d300b00330300310000c0000300f1
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 22336748547
noncomputable def c7t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc02c00cc0300c40f10000c00303003d
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c7t⟩
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  decide +kernel
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 22336748587
noncomputable def c8t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc02c00cc0300c40f10000c00303003d
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c8t⟩
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  decide +kernel
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 22336748727
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00310ff0cfcf3f0ffcf0f0fc030f0cc00000c000f000fc
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff00ff003300f03f330833d3008ff103c4cf100f4fc2
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 22336748787
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ffc00c03d3008c0303c4ffc00c4c3c0000c0033f03f1
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 23616748407
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030b003300c03d0000c0000c4c02
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 2304748407
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cc020cf733d330b03100f4cc00000c0000c703d
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 3584748407
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cc020cf733d330b03100f4cc00000c0000c703d
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 4864748407
noncomputable def c14tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f31c0c4331ccc4cc0f3000c00000c00c300031
noncomputable def c14tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00f330bcc200cff3d000b33dc0f433d3cf4c02
noncomputable def c14t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c14tl c14tr
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c14t⟩
theorem c14tl_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tl.values = true := by
  decide +kernel
theorem c14tr_closed : every (GhostNGram.checkLocal c14M c14S 1) c14tr.values = true := by
  decide +kernel
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c14tl c14tr (by decide +kernel) c14tl_closed c14tr_closed
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 12544748447
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cf00f3008cc2c0cc03100f4cc00000c00033033d
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 12544748567
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc08f020cf433100f4c0203303c03f00f000000c003300031
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fcf3f3cc3cf3303ccc333f0b033cccf0f3
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 12544748647
noncomputable def c17tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7cfc00c403df3000fc0000c003300cfc
noncomputable def c17tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03330cfc33f008cc23cf7f3d300bcc2
noncomputable def c17t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c17tl c17tr
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c17t⟩
theorem c17tl_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tl.values = true := by
  decide +kernel
theorem c17tr_closed : every (GhostNGram.checkLocal c17M c17S 1) c17tr.values = true := by
  decide +kernel
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c17tl c17tr (by decide +kernel) c17tl_closed c17tr_closed
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 12544748767
noncomputable def c18tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08cc20cf433100f4c0203f0cc03f00f000000c000300031
noncomputable def c18tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f00fcc3f0cfc3cf3333cccc333f0b0330ccf3f3
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tl.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 1) c18tr.values = true := by
  decide +kernel
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 15104748407
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcc020cf733d330b03100f4cc00000c0000c703d
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 16384748407
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f703130c403d3303cc00000c00f000031
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc2f30b033fcf4c020cf733d3cf7c02
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 17664748407
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcc020cf733d330b03100f4cc00000c0000c703d
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 18944748447
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03330ccc020cf733d330803d00c703103300003000cc0c33303d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 18944748647
noncomputable def c23tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4031c0c403df3000fc0000c0033030fc
noncomputable def c23tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcc2c0ccc33300bc02ccf4f3dfcf4cc2
noncomputable def c23t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c23tl c23tr
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c23t⟩
theorem c23tl_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tl.values = true := by
  decide +kernel
theorem c23tr_closed : every (GhostNGram.checkLocal c23M c23S 1) c23tr.values = true := by
  decide +kernel
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c23tl c23tr (by decide +kernel) c23tl_closed c23tr_closed
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 22784748447
noncomputable def c24tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf703133c7cf1f303c0c0000c003300031
noncomputable def c24tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330bcc2c0cff3d0cf733d3cf4c02
noncomputable def c24t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c24tl c24tr
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c24t⟩
theorem c24tl_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tl.values = true := by
  decide +kernel
theorem c24tr_closed : every (GhostNGram.checkLocal c24M c24S 1) c24tr.values = true := by
  decide +kernel
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c24tl c24tr (by decide +kernel) c24tl_closed c24tr_closed
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 22784748467
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc4cf1ccc70310cc4f31f030cc0f3000c00000c00c300031
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0ffcc23008cc200ccf3dfcf433d00f703dccf7002
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 22784748647
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf100f4031f0c4cf13303cc00000c00f003c3c
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc2f30b033fcf4c02f0f433d3cf7c02
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 22784748667
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00c4cf1f3c7cc00000c003303c3c
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcc2c0cfc023cf7f3d3008cc2
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 25344748567
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d30080310cc403d0f00fc00000c0033003cc
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcff3c0ff0ff03cccf33308fc2c0cc3f3
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 25344748767
noncomputable def c29tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d30080310cc403d0f00fc00000c0033003fc
noncomputable def c29tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33cc3f30f08fc2c0ccff3
noncomputable def c29t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c29tl c29tr
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29tl_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tl.values = true := by
  decide +kernel
theorem c29tr_closed : every (GhostNGram.checkLocal c29M c29S 1) c29tr.values = true := by
  decide +kernel
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c29tl c29tr (by decide +kernel) c29tl_closed c29tr_closed
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 8768748587
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f00cc03d300b03303c7c0c00c400c0000c003030cf1
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 12608748587
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03300f4c02c0cc03103c4c0c0000c00f030cf1
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 21568748587
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf10cc40f1f333f0c0330031f030cc03030f000000c000300f0c
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccfcf3fc0ff0f300fcc3f0ccccc2c0ccc0200f433d3c0b333
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 25408748587
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f13fc40313f33fcc33c7f0c3330f000000c00f033ccc
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ffcfccc3f0cfc0f3c3cf0333008f02cccc3f3
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 8768748787
noncomputable def c34tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3133c4ffc33f3cfcfff3c3c0cf03000000c003c03f3c
noncomputable def c34tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcfc3cf3f3333f033ccccc023fc403d3c080f3
noncomputable def c34t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c34tl c34tr
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34tl_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tl.values = true := by
  decide +kernel
theorem c34tr_closed : every (GhostNGram.checkLocal c34M c34S 1) c34tr.values = true := by
  decide +kernel
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c34tl c34tr (by decide +kernel) c34tl_closed c34tr_closed
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 12608748787
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf13fc4031f3f3ffc03c7c3c3cf0f000000c0030f3f3c
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcfcc30f033c333cccc0333008f02c0cf0f3
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 21568748787
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4cf10ff0ffc00c4fc0f0f0cc00000c000f00cfc
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff0ff33fcfc2c0ccc0200f433d33083f3
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 25408748787
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3ffc0cc03d30083f333c4ffc00c7c3c0000c0033f03f1
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 12691948407
noncomputable def c38tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc200f4c023c08f000000c000c00031
noncomputable def c38tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cf00fcc3f333033b03330ccf33
noncomputable def c38t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c38tl c38tr
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38tl_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tl.values = true := by
  decide +kernel
theorem c38tr_closed : every (GhostNGram.checkLocal c38M c38S 1) c38tr.values = true := by
  decide +kernel
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c38tl c38tr (by decide +kernel) c38tl_closed c38tr_closed
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 12723948407
noncomputable def c39tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008f020cc403d0cf43c03f00f000000c003300031
noncomputable def c39tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcfcf00fcc3f3333ccf0333f080fe30cf0f3
noncomputable def c39t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c39tl c39tr
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39tl_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tl.values = true := by
  decide +kernel
theorem c39tr_closed : every (GhostNGram.checkLocal c39M c39S 1) c39tr.values = true := by
  decide +kernel
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c39tl c39tr (by decide +kernel) c39tl_closed c39tr_closed
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 25479148407
noncomputable def c40t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cccf30f38cc2303b3ce03f403dc0f40310000c00c0c4c02
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c40t⟩
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  decide +kernel
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 25491948407
noncomputable def c41tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc23c000310000c000c0003d
noncomputable def c41tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  decide +kernel
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 25511148407
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3008c3df0f4cfd00c7c310000c00f00003d
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03333cfcf30ff8ffe330bcc2f0fbffe
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 25523948407
noncomputable def c43tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f43c00000c003300fc0
noncomputable def c43tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fcf03fc3ff0333308fc20ff8cf3
noncomputable def c43t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c43tl c43tr
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43tl_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tl.values = true := by
  decide +kernel
theorem c43tr_closed : every (GhostNGram.checkLocal c43M c43S 1) c43tr.values = true := by
  decide +kernel
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c43tl c43tr (by decide +kernel) c43tl_closed c43tr_closed
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 2496748447
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300b03333cc0310000c00033003d
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 2496748647
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc0c403dc0f70fc0000c0003f0031
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3f00b03333cc3cf
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 3779948407
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df0c403dc0f4031c0c4c000003000f000c31
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcf30f3f3cf303b033c3f4c02f008cf3
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 3783148407
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f0333008c0e33cc03dc0f40310000c00c0c40fd
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 3786348407
noncomputable def c48tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcec038c0e3008002c00800e03f403dc0f40310000c00c0c43fd
noncomputable def c48tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cfcfcccf30fccff303cc033c0cf3ce33383ce3f3b0f3
noncomputable def c48t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c48tl c48tr
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c48t⟩
theorem c48tl_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tl.values = true := by
  decide +kernel
theorem c48tr_closed : every (GhostNGram.checkLocal c48M c48S 1) c48tr.values = true := by
  decide +kernel
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c48tl c48tr (by decide +kernel) c48tl_closed c48tr_closed
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 3789548407
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0ec0cccf300f40fd0000c0000c4c02
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 3799148407
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0ec0cccf300f40fd0000c0000c4c02
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 3802348407
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0c38f020008c02003803d03f4f000000c0000c43fd
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3c3f3c3cccf3cfcc333cccc0333338fcec0cc0f3
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 3805548407
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f3cc0ec0cccf300f40fd0000c0000c4c02
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 3811948407
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703d30f7c3d00c70310000c00f00003d
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc0cccf3300bc0230fbcf3
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 1) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 3815148407
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f403dc0f4c3d00c70310000c00f003c31
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc0cccf3300bc0230fbcf3
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 3818348407
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0f40fdc3f70310000c0000c403d
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf330fb03333cc3cf
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 3821548407
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf333c3cff0ccc3ec0cccf303f403dc0f40310000c00c0c4c02
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 3831148407
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3ec0cccf300f40fd0000c0000c4c02
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 3834348407
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3f03330f80fe33cc0fd30080310000c0000f43c2
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 3837548407
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3ec0cccf300f40fd0000c0000c4c02
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 5063148407
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf033b03333cc03d0000c0000c4c02
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 5095148407
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c0f4c3d300b0310000c0000c403d
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3c3fb03333cc3cf
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 1) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 8896748407
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf3300803100f43000000c003c00f02
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 11456748407
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3f03303cccf300f4c020000c0000c4302
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 15296748447
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff300b03333cf03100f4ccc0000c0000c703d
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 15296748647
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc02c0cfcf3f0f403100f4cfc0000c00f3f0c02
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 16579948407
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3100f4c3df00003100030003000c31
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcf30ffcffff03b033f3f4c02f008cf3
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 16583148407
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f703d33f70310000c0000c403d
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcf3f03b03333cc3ff
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 16586348407
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc0f4cfdf3f70310000c0000c403d
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33bc0e033800e000b002300b00e
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3cc0330f3b3ceff3b033
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 1) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 16589548407
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff3008cfdf3f40310000c0000f7c0e
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 16599148407
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f403d0000c0000c4c3d
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf3f00bc0ec0cfcf3
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 16602348407
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038f0e0038c023c08c0e3ff403d33f4f000000c0000c4002
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30ffc3f3c3cccf3cfcc333cccc033f33bfcec0cc0f3
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 16605548407
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd00c7c310000c00f00003d
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f0ffcfff33cfcf3f00bc0ec0ccc3f
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 16611948407
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40310000c00f00003d
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf3f00bc3ec0cfcf3
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 16615148407
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00f4c3df0f40310000c00f003c31
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3cc3ff3fff033300bc02f0f8cf3
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 16618348407
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc3ec0cfcf33008cfdf3f40310000c0000f7c02
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 16621548407
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233f7cfd300803d0000c0000c7c3d
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcf3c0cfc3333cccff
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 16631148407
noncomputable def c77t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ec0cccf300f4cfd0000c0000c4c02
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  decide +kernel
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 16634348407
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c23ff7ffd3008c3d33f40310000c0000f7cfd
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3cc0ff0fffffec0cc3fe33fbcfe3ff8cf3
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 16637548407
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233f7cfd300803d0000c0000c7c3d
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffc0cccf3f3cfcff
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 17863148407
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ff333b03333cc03dc0f40310000c00c0c4c02
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 17895148407
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfcfec0cfcf3f00bc3d30080310000c0000f4cfe
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 21696748407
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c433100f43c00000c003300fc0
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33308fc2c0cf03f
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 22976748427
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc4cff1c00c7f3cc000c40ff1ccf33c0cc0cf33000c00000300030330f3cc
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffc30f3cc3cf03ff0c008003dc00f4fff10ffc73ff1fffc4c033
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 22976748527
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3f300310fc430c0000c003c00ccc
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f33c0b033cccccf3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 22976748587
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f100f4fcc00c40f13030f0c0000c003c00ccc
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff300fc33fc3cccf33c0b033cccf3f3
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 22976748727
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4ffcf3f03fcfff0fc0f0f0cc00000c000f00cfc
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff03fc0cccf3c3fcc02330803d0fc4ff10cf4fc2
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 22976748787
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30ffc03d300b0333ff00310000c0033f03f1
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 24256748407
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03333cc0ff00f4c020000c0000c43c2
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 11009068587
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f3008c3d000bc0230c4c0c00c7c000000c00003003d
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 22529068587
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f300803d30f7c0230c4c0c00c7c000000c0000300f1
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 23809068587
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc4c310030c0c3c30f00fc03c000000c000c03cc0
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fff02030bcc2300bc0200f4c3d3cf4f02
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 25089068587
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc03ff008c3d300803330c4c0c00c7c000000c00003003d
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 16449068587
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f300803d30f7c0230c4c0c00c7c000000c0000300f1
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 1037868747
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c403d0cf0f3c00c4fc000f0f000000c003300c3c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3cfccf0ec0cf3333308fc203f4c023c08c0e
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 1) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 1165868747
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00c40f100f0c3c0000c003c0033c
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33f08c0e3008f023308f0e
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 237868787
noncomputable def c96t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0200f8c0300c403d0000c0000f3002
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  decide +kernel
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 8449068787
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d30f0f3c00c4f000000c000c0003c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc203ccf023cf4c02f00bf02
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 9729068787
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33100f433c3cf0031330003c0000c003c00c3c
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccc2f3080f3f008f020cf4f3d300bf02
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 11009068787
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf003100f403c0000c003c00c3c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc203ccf02300bc020c0bf02
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 12289068787
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f31fcf3c3c3cf003100f3f00f303c000000c003c00c3c
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf03cc0330ccc30ffc0bc023c08f3d00f4c3d300bcc2
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 21249068787
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33100f4f3c30f033c00c43c03f00f000000c00330003c
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0fff308fc2ff08f02fc08c020cf4f3df008cc2
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 22529068787
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03cc0ff300803d30f7c0200c4cfc3ff003c0000c0030f03f1
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 23809068787
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4f3c00c403d3c0003c0000c000c00c3c
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0bfc203cff02300bc023c0bcc2
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 839468787
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3f038c0230380f300f4031c0c403c0000c00c0f303d
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 842668787
noncomputable def c105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0230380310000c0000f003d
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  decide +kernel
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 845868787
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cf033303bc0e03cf03dc0c403dc0f0000300003c00c4c02
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 4737068787
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc008c0203cc0310000c0000f003d
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 8478188407
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003c00e300bc023038c3100f7c000000c0000c4c3d
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 21278188407
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d0cc403130c4f313303f000303c000000c003c03cc0
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc30e0038c0e3c3bf02330bc023cf4c023c0bcc2
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 23838188407
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d30c4f3100f7f00f303c000000c003c00031
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0038c0e3c3bf020308302300bc023c0bcc2
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 25118188407
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc03f303bc02003803330f4c3100f7c000000c0000c4c02
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1118188467
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002300800e00c40f10000c00303003d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 1079788487
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c00c40f13300fc00000c003c00c0c
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f33f0803e3008f02330833e
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1207788487
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c40f100f4c0c0000c003c00f0c
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc33e3308fc200fb033
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1207788687
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0cc3fd300803e00c40f10000c0030f003d
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 766188447
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0f8c0200f80f300f4031c0c4c0c0000c00f03303d
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 766188467
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0200f80310000c00303003d
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 766188487
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cf0f333cf03300fb03e03cf03dc0c403df0300003000c0c00c4c02
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 8510188407
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f4c3d3cf4f000000c000c00031
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cc03e3c0bf02f308c3e
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 21310188407
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3d3008c3d0cc403d0cf43c03f00f000000c003300031
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff30f833e3cf8fc2ff08cc23c0bf02f30803e
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 4929548447
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f033003cc0200f703d0008033
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 11028748407
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f0038c02f00803330f4c3100f7c000000c0000c4002
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 11060748407
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d0cc403130c4f313303f000303c000000c003c03cc0
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0f003c03e00ccc0f3308f02fc08c023cf4002f00bcc2
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 11070348407
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03cc00f00f8c02f00803330f4c3100f7c000000c0000c4002
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 11329548447
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f000cc000f0c008c03d0000b3002003c40031300c730000000030000c030003d
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 12609548427
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f00cc00f300803d30f7c0230c4c0c00c4c000003000f0000f1
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 12609548627
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc0230f4c0200cc03103c7c000000c0030f003d
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 12609548647
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc02f0f4c0200cc03df0c40f130f00003003c0000c4c3d
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 12609548667
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc02f00803300c40f10000c0030f003d
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 19019148407
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc023038c3300f40fd0000c0000c7002
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 21761548447
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f300803f00f4cf1f3c703d03c4031c0c4c0c0000c00f0330f1
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 21889548467
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c7c0c0000c003030031
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc0300fcc0200f703dc008c03
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 22145548467
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0300fcc02000b002000c03103c400c0000c00303003d
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 22209548467
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0023008c0300c40f10000c00303003d
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 22337548467
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0023008c0300c40f10000c00303003d
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 21825548487
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff00300ff03df3c403d300b0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 21889548487
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff00300ff03df3c403d300b0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 22145548487
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f4c02c00c0310000c0030300f1
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 22273548487
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f4c02c00c0310000c0030300f1
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 22337548487
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc02c00cc0300c40f10000c00303003d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 22465548487
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300ff03df3c403d300b0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 22593548487
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300ff03df3c403d300b0f1c0c40f1f0300003000c0c00c4cf1
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 22785548487
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c00c40f13300fc00000c003c00c0c
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0f3cfcc03f3f0b0333008f02330b333
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 1) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 22913548487
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200c40f100f4c0c0000c003c00f0c
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff3f300ff3333308fc2c0cf0f3
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 21889548687
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc0300ff03df3c403d300b0f1c0c40f1f0f00003000c3c00c4cf1
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 23169548447
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f40f1c0c7331c3c4c0c3c30f000000c003300031
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0cf03c0ff0c23308f02ccf4c020308303
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 23169548467
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333dc0f433dc3c733103c403d00c4c0c3c30f000000c003303031
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00ff3033c0f03f300f0c23308f02300b3020308303
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 1) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 23169548487
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433dc3c433103c403d00c4c0c3c30f000000c003303031
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fcf03c30f03f0c0ccc2c00c0c23008f02c30b303
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 23809548527
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc03f00f4c02030bc0c00c400c0000c003030cf1
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 23809548727
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03c03f00f000000c003303c3c
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcfc20308cc20ccc33d3008ff10cc4cf100f4f02
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 23943948407
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x338cc2f3080c23008f02c30833d00f703d00c40003000f00c0c733d
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0fc03fc0fc33f33ccf33fccc333333bccecccfcf3
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 23975948407
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bc3d300803d0000c0000c4c3d
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc33303f8cfef3f8cf3
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 23991948407
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc3f33f833333cc3fd30080310000c0000f40c2
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 24129548447
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d300f40cf1300c4c0f1333c4330cccc333000000003000cc0300031
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f00ccc003f300fc0cc20f30830c2cc00800c2cc30b3cc2
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 24385548647
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f30fc0c3300bc020f0c03d00c4c3100f00003003c0003f0c3d
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 24551948407
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f30fc0c300f80fe0f0cc0200f4c3d00c40003003c0030c7c02
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 25025548447
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3cc03fc3ccc0203cccf300f4031c0c4c0c0000c00f03303d
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 25095948407
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f70fdc0c403d0000c0000c703d
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3bc0e333bcce300bc02cff4ffdfff4c0e
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03ff3cc3f303cf0f333cf3f3
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 25099148407
noncomputable def c159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f4c3d00f703df0f703130c7c000000c0000c7c31
noncomputable def c159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383cef0380cec33bc02003b002fff4002300b00e
noncomputable def c159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c159tll c159tlr
noncomputable def c159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff333cfcf30fcfc3303cf033ff3803330cf0f3
noncomputable def c159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f00ff03ff0fccff
noncomputable def c159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c159trl c159trr
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c159t⟩
theorem c159tll_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tll.values = true := by
  decide +kernel
theorem c159tlr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tlr.values = true := by
  decide +kernel
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c159tll c159tlr (by decide +kernel) c159tll_closed c159tlr_closed
theorem c159trl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trl.values = true := by
  decide +kernel
theorem c159trr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159trr.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c159trl c159trr (by decide +kernel) c159trl_closed c159trr_closed
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 25102348407
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3d00c70310000c00f000c31
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f03bcceff38c02f3f4ffdfff7c02
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3c3cccf3f3cf3f3
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 25115148407
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3d33f400200c4c310000c00f00003d
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc03f30fc0330038c0ef0380f3
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 25127948407
noncomputable def c162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc023ff4cfdf3f7ffd30f7c3100f7c000000c0000c7c3d
noncomputable def c162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3f3fbffe0fcfc3f
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c162t⟩
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  decide +kernel
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 25134348407
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02f0f8ffdf0f4cfd300bc3100f7c000000c0000c4c3d
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3fffbc330fcfc3f
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 25159948407
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3cc03fc3cfc0e03cccf3300803dc0f40310000c00c0c4c0e
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 25191948407
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e300bcfdfff7c0230f7c3100f7c000000c0000c7c3d
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3f300ffffef3f8ffe03cfc3f
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 25409548627
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f43f1fff003100f4cfcf3f3c000000c00f0f0ffc
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3f0080f300fc0ff
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 25409548687
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083f100f4ffc0000c0033f0031
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcc03ff0ffcff
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 415148567
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330c800e000c0310000c00303003d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 447148567
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc0c0c300f8c323ccbc0300c4c0c3c303000000c003c0003d
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 10626348587
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c00f30c8003300c03100f400c0000c003030032
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 22146348587
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00f4c32f00c0310000c0030300f1
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 2946348727
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf31000f7c0fccc0f000fc000c4f3c0fcf0003c00000030000cf00303c
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33ff3f20cfc8f3f23c00fff3d0c0cb3f3d03cf43f3d3fcf73032
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 392748767
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3203380310000c0030f003d
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 405548767
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc30338c323ccbc0300c4c3c3cf03000000c003c0003d
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 415148767
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3f00cf32033830300f4f3c00c4f000000c0030f0c32
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 421548767
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3203f80310000c0030f003d
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 424748767
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0303f8c32f0c8cfe30f403100f4c3c0000c00f0f3c3d
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 427948767
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc0303f8c3ef0f8cfe30c803100f4c3c0000c00f0f3c32
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 440748767
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffbc0300f4c3203f8ffc00c4c3c0000c0033f03f1
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 447148767
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0fcc30f0fc033cc80fefc0c03d3cf00313c00000300030030f0c32
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 2946348787
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc32f00c0310000c0030f003d
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 10626348787
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0cf0f3c00c4f000000c000c00c3c
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc3f30ff030cc8f32f00c0c3
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 15746348787
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00cc32f0c80ff30f403100f4c3c0000c00f0f3c3d
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 22146348787
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff00f4c32f00cffc00c4c3c0000c0033f03f1
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 533548587
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc030038c0e000c03d00c800c0000c0000c4c32
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 533548787
noncomputable def c186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc803d30c803c0000c003c00031
noncomputable def c186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3330fc03303830e3c3bf03
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tl.values = true := by
  decide +kernel
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 1) c186tr.values = true := by
  decide +kernel
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 8223148407
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ef00c03d0000c0000c4c32
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 565548427
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300f4c3230f80cc0000c000030031
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 565548447
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80310000c00033003d
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 565548527
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc33cf8f3230fbc0300f40cc00c43000000c003c00c32
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 565548627
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0c3c0000c00f003c3c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0f8c3200f4c3df0f7c32
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 565548647
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03f0cbc3d30c8c3e00f7cfc00c40fc0000c0033f0c3d
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 565548667
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80310000c0003f003d
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 565548747
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0333f8ffe30c803d0ff4c3e00c43fc3ff00fc0000c0033f03f1
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 568748407
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f803d0000c0000c40fd
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 3131948407
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ecfc8c320fc8ff2c3f403dc0f40310000c00c0c73fd
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffffbc03f33c3fecff8cfe03fb0fef3f8ffe
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 15931948407
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffd30cbc3200f7c3d0000c0000c7cfd
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffef00ccfff3f83fef0f80fe33f8ffe
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 3135148407
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3ef00c03d0000c0000c4c32
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 8255148407
noncomputable def c199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c0cff00cc3e3cfbf0330c803100f43000000c003c00f32
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  decide +kernel
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 15935148407
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00cc3ef0f80ff30c8c3df0f40310000c0000f7c32
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 8258348567
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc32300fc0300c403d0000c000030032
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 8258348767
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30c80f2f00c0310000c0000f003d
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 10837548407
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00ef00c03d0000c0000c4c32
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 21058348447
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32f00c0310000c00033003d
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 21058348647
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cbc3d30cbc0300f7cfc00c40fc0000c0033f0c3d
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 21058348767
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fcbc0330fc03100f40fc0000c000ff0c32
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 22341548407
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3100f4c3df00003100030003000c31
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff03bc0330ffc3233f7cfd30c8c0e
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 22344748407
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3fc3f4c32303803dc0f40310000c00c0c40fd
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 22360748407
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c8c0ef00c03d0000c0000c40fd
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 22373548407
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f40310000c00f00003d
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fcc3ef3f4c32f0cbc3e
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 1) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 22376748407
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f4c3df0f40310000c00f003c31
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fcc3ef3f4c32f0cbc3e
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 22379948407
noncomputable def c212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0fbc3230fbc03f3f40fd33f40310000c0000f4c32
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c212t⟩
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  decide +kernel
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 22383148407
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c8c3ef00c03d0000c0000c40fd
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 22392748407
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c8c3ef00c03d0000c0000c40fd
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 22395948407
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83fd30c803d0000c0000c40fd
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcffe03f8cfe0ffbc03
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 23637548407
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffc0c0cef00fcc330c803100f43000000c003c00f32
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1026348527
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc323ccbf3300c4ccc3f30f000000c000c3003d
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 3586348547
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f703100f7ccc0000c003330031
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0ccc32ccf4f3dfcf4cf2
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 4866348547
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc7031f3300310cc40ccc330cc00000c00f300ccc
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fcf230c8cf230ccf3dfcf433d00f703dccf7032
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 16386348547
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c7c3100f4ccc0000c00f003ccc
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cbcf2f0ccc320cf4f3dfcf7c32
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 17666348547
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3cbc33f0cbf3d30c8cf20cf403100f4ccc0000c00f330f3d
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1032748567
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ef0cc03d30c800e33300310000c0030300f1
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1045548567
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf320c3bf3300f4fcc00c4f000000c003330c32
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 1048748567
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf320c3bf3300f4fcc00c4f000000c003330c32
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1064748567
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4031f0c4cf1f030ccc0000c00f003ccc
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33e3cfbf3ef0c8c3e30f7c3d30cbc3e
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 3586348587
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c03d30cbc3333300310000c0030300f1
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part045
