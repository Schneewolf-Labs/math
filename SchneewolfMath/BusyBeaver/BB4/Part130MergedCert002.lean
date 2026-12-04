import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c2105M : Machine 4 := unpackMachine4 12403843357
noncomputable def c2105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc08f0020300800c1000c000cc00c073002
noncomputable def c2105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c0333003cc30330c0f8c033f00cf3033
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c2105t⟩
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  decide +kernel
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 17523843357
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3300fcc0330c308303e00ccf3002030080301000c000cc003040302
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 18803843357
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fc0333003cfc0330c0f8c033cc0cc03023c0080c02003040030003300301cc00830c2
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 22643843357
noncomputable def c2108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x304030103c040ccc000c00cf00033003cc
noncomputable def c2108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3080f020c3080c020f30403c10cf040302
noncomputable def c2108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c2108tll c2108tlr
noncomputable def c2108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc30fe0f3f80f3e0c0f8033e0ccf83f3e
noncomputable def c2108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fccf3f303fcc03f003cc0cf300fccc33f
noncomputable def c2108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c2108trl c2108trr
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c2108t⟩
theorem c2108tll_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tll.values = true := by
  decide +kernel
theorem c2108tlr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tlr.values = true := by
  decide +kernel
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c2108tll c2108tlr (by decide +kernel) c2108tll_closed c2108tlr_closed
theorem c2108trl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108trl.values = true := by
  decide +kernel
theorem c2108trr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108trr.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c2108trl c2108trr (by decide +kernel) c2108trl_closed c2108trr_closed
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 23923843357
noncomputable def c2109t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3300fc30c20c0f80333003040c02000c000cc00c040302
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2109t⟩
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  decide +kernel
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 883843377
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80f303040300330302
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 2163843397
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f020c0b3023c080c100c00ccc3330c1
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ffccc0f3c3cf333f308c3e0cccf33
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 3443843397
noncomputable def c2112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02c008c020c080c1c3070cc00c00cc0004002
noncomputable def c2112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf00f3ccff3303cf0330cccc3e330bcc200cf333
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2112t⟩
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tl.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tr.values = true := by
  decide +kernel
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 4723843397
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc08c020c0b30203070c100c00ccc330002
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c03cf33fccc0f3c0cc333f308c3e00cf333
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 9843843397
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f080c10f043020f30c0100c00f00330f01
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3f3c03f30f3ff833330f8f3e33f80f3
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 11123843397
noncomputable def c2115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bc020c0b30203070c100c00ccc330c02
noncomputable def c2115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ff3303cf0f30ccf333f308c3ec0ccf33
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2115t⟩
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  decide +kernel
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 22643843397
noncomputable def c2116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f083c13f043020f300c100c00f00330cc1
noncomputable def c2116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc3f3c0ff33f3ff83330cf8f3e33f80f3
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2116t⟩
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tl.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116tr.values = true := by
  decide +kernel
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 1) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 23923843397
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f833303cc30200c00cc0304cc2
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 883851437
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc130f00fcc3f003c00c0c30f0c303c
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33c08c3e03cc30203370cd3337302
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 883859437
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340c1c30700d03f30fc00c3c3030f0001
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3cc08f02c008c020c08c3e
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 883867437
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x304ffcfff3cfc03f0cfc0ff0c3c3fc3ff0f3c0030f0c0cf00fc3c3c
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03cc3fec3f8cfecff8c3e0c0b03e3f34ccdf3343cdff340fe
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 883891437
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f00fc33f0f3cf0f033cfcf3ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f33cf830230f8cfe3f37ccd0f340c13ff3ffc3337fcd
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 883907437
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3f03fc03f0f3cfcf0cfc30f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f3fcf833e3cf8cfe0c08fcdff34ccd03043c1f334c3e
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 883931437
noncomputable def c2123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03cccfdf3f4302f0f00fc00c3c3030f00c1
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  decide +kernel
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 883939437
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3ef0fbcfdf0f4cfd0c0bc0133f3cfcf0f0030f0c0c3c03f00c1
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 883947437
noncomputable def c2125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80f30c08cfdf3f4c3ef3f00fc33f0c3c00c3c30f0f00c1
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  decide +kernel
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 883971437
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc30230f8cfdfff00c1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 883979437
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc0307cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccc3e33f8ffe3ff7ffd33f7cfd0ff4302
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 883987437
noncomputable def c2128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c2128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3fe3ffbffe0c08c3e0f04cfdf3f4cfe
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2128t⟩
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tl.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128tr.values = true := by
  decide +kernel
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 883851457
noncomputable def c2129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c0f333c03c30f000c3030ccc0cf0
noncomputable def c2129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c13c040c10ff33fc30070c1
noncomputable def c2129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2129tll c2129tlr
noncomputable def c2129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3023c0803ecf34fcd3c34ccd0f34302
noncomputable def c2129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcccfe0cfb33e3cf8ffe
noncomputable def c2129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2129trl c2129trr
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2129t⟩
theorem c2129tll_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tll.values = true := by
  decide +kernel
theorem c2129tlr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tlr.values = true := by
  decide +kernel
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2129tll c2129tlr (by decide +kernel) c2129tll_closed c2129tlr_closed
theorem c2129trl_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129trl.values = true := by
  decide +kernel
theorem c2129trr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129trr.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2129trl c2129trr (by decide +kernel) c2129trl_closed c2129trr_closed
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 1) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 883859457
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc08c3e30340c1c3070fc00c00fcc004c02
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 883867457
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc3ecc08f0200ccc023037002030403003f30fcc304302
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 883875457
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fb3023c0b033300b0c130370fc00c00fc0304302
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 883891457
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04fc13c040c133040fc0ff003c00c00f00cf0c01
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33cf8cfe3ff803e30f8fcd3c34ccd0c0833e
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 883899457
noncomputable def c2134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc00f30c0fb300200c08003300008000d0c0340001000c000fc003043002
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2134t⟩
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134t.values = true := by
  decide +kernel
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 883907457
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0f04c0d3c343fc00c00f003f00c1
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f8ffe03cc33e0c0803e30f8f3e
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 883931457
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc3ef0fbcfdf0f4cfd0c080c1f3f3c0103f0030f0c3c3c33f0c3d
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 883939457
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c00fcf004c3d
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 883947457
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc0230f4c02030403003f30fcc304302
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 883955457
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008c3d30080c100c00fcc3f30c1
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccc3ecc08f02fc0b033
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 883971457
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e030403003f0c3d
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 883979457
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03ccc3e3ff430233f8cfd30f40fd030403003f03fc0f043fd
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 883987457
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f43fc00c03f003f00c1
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03cccfe0c08c3e03f83fe
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 883843477
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80f3030403003f0302
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 3443843497
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03cf0f330fb3023c0b03330080c1c3070fc00c00fcc004302
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 4723843497
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3cc0333c08c3ec0cc302c008c02030403003f30fcc307302
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 8563843497
noncomputable def c2146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203070c130080fc00c003cc0f30fc
noncomputable def c2146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30cc0f3c3ccc3ecc08f02fc0b033
noncomputable def c2146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2146tl c2146tr
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2146t⟩
theorem c2146tl_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tl.values = true := by
  decide +kernel
theorem c2146tr_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146tr.values = true := by
  decide +kernel
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2146tl c2146tr (by decide +kernel) c2146tl_closed c2146tr_closed
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 11123843497
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0f0430200f83fc00c00f003f00c1
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f33cf8cfe3ff83f3
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 16243843497
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03cc0c100c00fcf004302
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 21363843497
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f80f3030403003f0302
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 23923843497
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83c10c083fc00c03f003f00c1
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f333f83fe3ff83f3
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 883843537
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f330f8cfe3ff80c10f040fc00c03f00ff0302
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 883843557
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccc3e33f8ffe03043c100c00fc0ff0302
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 2163843577
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c230f80f3030430200c003c03f00c2
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 4723843577
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203043c10c080fc00c00f00fc03fc
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c3fe30f80fe33f8ffe
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 6003843577
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08302cc08f0203070c100c00fcc3f0c02
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3cc00f033f0333f08c3e00cc0f3
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 8563843577
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e3cf80f3030430200c033003f03c2
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 9843843577
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c203c0830c20300800c100f0403020cc04300100c0400fc000c000f000ff00f01
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0033cc0cf3003c00f300fcccc0f00ccc3c3e0c3f8303e03f08003e030f80f33
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 2 3 2 0xc0), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 11123843577
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e03cc30200c00fc03043c2
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 12403843577
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c2f3083c2fc0b3023c08cc2f00b0c1300b0fc00c00fc0304302
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc3cff3303cf00fcccfc330ccf033ff08c3e30ccf33
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 14963843577
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08ffc03043c103f0cfc00c03f030f03fc
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc3fe30f80fe33f8ffe
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 17523843577
noncomputable def c2161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c00fc03043c2
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2161t⟩
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  decide +kernel
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 18803843577
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc0bc020c0b30203070c100c00fcc3f0c02
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3ccc3f30fb033cf08fc2ff0bc33
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 21363843577
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff3ff8c3e33f80f30c080c10f040fc00c03f00ff03c2
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 22643843577
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cccfe3ff83f30f083c10c083fc00c00fc0304c3e
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 23923843577
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c00fc03043c2
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 25203843577
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f333f8ffe0fcc3020f083fc00c00fc0304c3e
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 883843597
noncomputable def c2167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f3030430200c00fc0ff0c3e
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2167t⟩
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  decide +kernel
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 887051237
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e030403000300cd
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 887051257
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd00080c100c000c00070c1
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3e0c0b3023c08033
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 887051277
noncomputable def c2170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc3ecc08f0200ccc02c334002c30403000300c10334302
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2170t⟩
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  decide +kernel
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 887051297
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f330fb3023c0803330080cdc3340c100c000cc304302
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 887051337
noncomputable def c2172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e030403000300cd
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2172t⟩
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  decide +kernel
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 887051357
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3040cdc33700100c000c00040c1
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303ccf023008302cc08c3e
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 887051377
noncomputable def c2174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0cd000b0c100c000c03040cd
noncomputable def c2174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3e0c0b3023c08033
noncomputable def c2174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2174tl c2174tr
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2174t⟩
theorem c2174tl_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tl.values = true := by
  decide +kernel
theorem c2174tr_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174tr.values = true := by
  decide +kernel
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2174tl c2174tr (by decide +kernel) c2174tl_closed c2174tr_closed
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 887051397
noncomputable def c2175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f330fb3023c0803330080cdc3340c100c000cc304302
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2175t⟩
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  decide +kernel
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 887051437
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c0c3000f00cd
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 887051457
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c0803e30f80c100c003c30040cd
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 887051477
noncomputable def c2178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fb3023c0b03330080cdc3340c100c003cc304302
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2178t⟩
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  decide +kernel
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 887051497
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0cd300b0c100c003c03040cd
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc3303ccc3ecc08f02fc0b033
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 887051537
noncomputable def c2180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03ccc3e0f3430233f83c10ff00c100f003003c03f003f00cd
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2180t⟩
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  decide +kernel
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 887051557
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e030403000f00cd
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 887051597
noncomputable def c2182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e030403000f00cd
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2182t⟩
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 1) c2182t.values = true := by
  decide +kernel
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 887059217
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203370cd000b0c100c0001030400d
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccc3e0c0b3023c08033
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 887067217
noncomputable def c2184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf300f8c3e03340300304302
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2184t⟩
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  decide +kernel
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 2167075217
noncomputable def c2185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f80f303340300304302
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2185t⟩
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  decide +kernel
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 14967075217
noncomputable def c2186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03cc0cd00c0c300304302
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2186t⟩
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  decide +kernel
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 887091217
noncomputable def c2187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80cd00c03300304302
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2187t⟩
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  decide +kernel
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 2167099217
noncomputable def c2188tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x19b200009c35019b202709c3500000c42b8819000004e21b8190000600009c35335d64e1385c000000000032010000000000180335d600000180335d6001385c00000000138819
noncomputable def c2188tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xc4370302000000006430200000027103020000085710302019ae00003e59019ae0270be59000064e215c35000cd00138849000cd4e138849019aec270be59
noncomputable def c2188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 28255557033013) c2188tll c2188tlr
noncomputable def c2188trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xcd02710aee000cd4e17c93a000cd00009762000cd4e2157620000602710db600006c2710db63364d0000048e3364d001384ae3364d4e1384ae000cd0007c93a
noncomputable def c2188trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x19b2c270b6f3019aec2710b57019b2000036f3019b20270b6f300006c42b86c3000064e21b6c30000600003693019ae00000b2700006001386c3019ae02710b57
noncomputable def c2188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 883730483950) c2188trl c2188trr
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 880468296846) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x4e21bc42b84e138001384e215c271002710c270b0270bc270902709000090000300000), (unpackWindows 5 4 5 0x19b2019ae000cd0000600000), c2188t⟩
theorem c2188tll_closed : every (GhostNGram.checkLocal c2188M c2188S 3) c2188tll.values = true := by
  decide +kernel
theorem c2188tlr_closed : every (GhostNGram.checkLocal c2188M c2188S 3) c2188tlr.values = true := by
  decide +kernel
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 3) c2188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 28255557033013) c2188tll c2188tlr (by decide +kernel) c2188tll_closed c2188tlr_closed
theorem c2188trl_closed : every (GhostNGram.checkLocal c2188M c2188S 3) c2188trl.values = true := by
  decide +kernel
theorem c2188trr_closed : every (GhostNGram.checkLocal c2188M c2188S 3) c2188trr.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 3) c2188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 883730483950) c2188trl c2188trr (by decide +kernel) c2188trl_closed c2188trr_closed
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 3) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 880468296846) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 14967099217
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x190c08cd70f4bd55335cbd2f554066e97a839000da84ecd4066807a839335c000f5540006a19819000004da06400042768196baba5e970000000001806baa0000601aea807a5c00000000c8040030009b35
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x335cbd42b3c0036a196c3335c3d42b3c00301366c3000c000da4ccd70000aa7000d09d9b0c0668f509e6019a0025d68066ea1375a000c3d432d80004ed030200010cc0c08066800048e000cbd432d8066af509e6
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40698626) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x697a00f5a86613b0136d426bd407a82f4b1e9600240018000), (unpackWindows 4 3 5 0x335c03340030000), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40698626) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 887107217
noncomputable def c2190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80f303340300304302
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2190t⟩
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  decide +kernel
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 2167115217
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f020c0b3023c080cd00c00c1c3070cd
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ffccc0f3c3cf333f308c3e0cccf33
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 8567115217
noncomputable def c2192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3e0ccc0f3033430200c0c300304cc2
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2192t⟩
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 1) c2192t.values = true := by
  decide +kernel
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 14967115217
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c3040cd00c0c3003070cd
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ffccc0f3c3cf333f308c3e0cccf33
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 21367115217
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc20f3430233080c100c0cf03fc00cd
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc0f333f8ffe0ccc3f3
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 887131237
noncomputable def c2195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0303f0cfc000cccc00f000c30300cc30f0
noncomputable def c2195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cccf30fcc03330cc0c3330c3c30ccc
noncomputable def c2195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2195tll c2195tlr
noncomputable def c2195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc083fdcff43023f040fd33043c1cf070fd
noncomputable def c2195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33cf8cfe30f833eccf8ffe
noncomputable def c2195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2195trl c2195trr
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2195t⟩
theorem c2195tll_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tll.values = true := by
  decide +kernel
theorem c2195tlr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tlr.values = true := by
  decide +kernel
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2195tll c2195tlr (by decide +kernel) c2195tll_closed c2195tlr_closed
theorem c2195trl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195trl.values = true := by
  decide +kernel
theorem c2195trr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195trr.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2195trl c2195trr (by decide +kernel) c2195trl_closed c2195trr_closed
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 887131257
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f33c08302cc08c3ec3f70c103f700100c0c0c0304c02
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 1) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 887131277
noncomputable def c2197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccc3ecc08f0200ccc02c3f7002c30403030300c103f4302
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2197t⟩
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 1) c2197t.values = true := by
  decide +kernel
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 887131297
noncomputable def c2198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fb3023c0b03330080fdc3f40c100c0c0cc304302
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2198t⟩
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 1) c2198t.values = true := by
  decide +kernel
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 887131337
noncomputable def c2199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c000c30300fd
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2199t⟩
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 1) c2199t.values = true := by
  decide +kernel
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 887131357
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303f430230f80c100c0c30303003d
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 1) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 887131377
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e30f80fd00c0c0c0304302
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 887131437
noncomputable def c2202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03cccfdf3f4302f0f00c100c3c3030f00fd
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2202t⟩
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  decide +kernel
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 887131457
noncomputable def c2203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f80c100c0c3cf0040fd
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2203t⟩
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  decide +kernel
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 887131477
noncomputable def c2204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc02c3f4c02c30403030f00c103f4302
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2204t⟩
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  decide +kernel
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 887131497
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0fd300b0c100c0c3c03040fd
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccc3ecc08f02fc0b033
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 887131537
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fc3ff00fc00c03f030f0cfc
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03ccc3e03f43fd0c08cfe
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 887131557
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c08c3e030403030f00fd
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 887131577
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffe03cccfe30f80fe0ff83fd0f040fd3ff003030f0cfc0304302
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 887139217
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230f8c3d00c3c0103040fd
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 887147217
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80f303f40300304302
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 2167155217
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0400fd0c3040cc10cf04c3f033fc0c0f0000c0c030333c000c1
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c00f3033cc300f0ccf80f3e00c08303e00cf83f3e
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 2) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 14967155217
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc30230f80f303f4cfd00c3c300307cfd
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 887171217
noncomputable def c2213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f330f8cfe3ff80fd0ff40c100c03f00f04302
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2213t⟩
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  decide +kernel
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 887179217
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccc3e33f8ffe03f43fd00c00c10f04302
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 887195217
noncomputable def c2215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30ff430200c00c103f4c3e
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2215t⟩
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  decide +kernel
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 2170243257
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c0b002300830203070c100c000c0004002
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f03303cf0f303fb0fecf08fc230f8033
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 1) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 2170243337
noncomputable def c2217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f80fe03cc30200c000c03043c2
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2217t⟩
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 1) c2217t.values = true := by
  decide +kernel
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 2170243457
noncomputable def c2218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0fe00f8c3e03cc3020308c0100c003c03043c2
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2218t⟩
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 1) c2218t.values = true := by
  decide +kernel
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 2170243537
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020ff00c10f0403c00c00f00fc00fc
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c3fe30f80fe33f8ffe
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 1) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 3450251217
noncomputable def c2220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f80fe03cc30200c00c100343c2
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2220t⟩
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 1) c2220t.values = true := by
  decide +kernel
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 3450291217
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f80fe03cc30200c00c100343c2
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 3450371217
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30200f40fd0ff40c100c00f00fc03c1
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03cc3f3033c3fe30f80fe33f8ffe
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 8570243217
noncomputable def c2223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3e03f80f30c083c200c03300304c3e
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2223t⟩
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  decide +kernel
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 14970243257
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08302cc08f0203070c100c0c0cc004c02
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303ff0fe3f08c3e03fb033
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 14970243277
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08302cc08f02c30700200c0c0c0304c02
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ffc3f80333f08c3e03fb033
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 14970243297
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20c0b3023c0b0c100c0c0c0304c02
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303ff0fe3f08c3e03fb033
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 14970243337
noncomputable def c2227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f80f3030430200c000c30303c2
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2227t⟩
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  decide +kernel
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 14970243457
noncomputable def c2228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f80f3030430200c0c3cf0043c2
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2228t⟩
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  decide +kernel
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 14970243477
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020f08302cc08f02c304c0200c0c3c0307c02
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ff03fb0fe3f0bfc230fb033
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 14970243497
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f020f08302cc08f02c304c0200c0c3c0307c02
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffc3303cf0f303fb0fe3f0bfc230fb033
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 14970243537
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08ffc03043c103f0cfc00c03f030f03fc
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc3fe30f80fe33f8ffe
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 14970243577
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f80fe03cc30200c0c3c03043c2
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 14970243597
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f80fe03cc30200c0c3c03043c2
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 16250251217
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ff003f8303e00cf800f303308300d00c0800c1000c0c0300c30403c2
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 21370243217
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff3ff8cfe0ff80f330f83020f080c100c03f00f040fe
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 2173443257
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302000b00230080c100c000c00070c1
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033f0333c08c3e00cc0f3
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 2173443337
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f80f303040300030302
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 2173443457
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e03cc0c100c003c3004302
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 2173443537
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033cffe30f8cfe03cc3c10ff00c100f003003c03f003f0302
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 3453451217
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f80f300340300304302
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 3453491217
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f80f300340300304302
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 3453571217
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3f3033cffe30f8cfe03cc3fd00f40fd030403003c03f00f04302
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 8573443217
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cc30200c03300304c3e
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 9853443217
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f0033c0333000f8303e003cc0c0200c080301000c030010030430c2
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 14973443237
noncomputable def c2245tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300ccfc000c30300f0c3c033000c3030ccc03f0
noncomputable def c2245tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc10f070c13f300c13304ccc0f300cc3c33f0cc3333cc
noncomputable def c2245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2245tll c2245tlr
noncomputable def c2245trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e33fb33ef0f833e3cf8f02fc083023f07fc1cc08c3e
noncomputable def c2245trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc3fccfff3fc3f3cfcccf303cf0f3f3cc0ff
noncomputable def c2245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2245trl c2245trr
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2245t⟩
theorem c2245tll_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tll.values = true := by
  decide +kernel
theorem c2245tlr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tlr.values = true := by
  decide +kernel
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2245tll c2245tlr (by decide +kernel) c2245tll_closed c2245tlr_closed
theorem c2245trl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245trl.values = true := by
  decide +kernel
theorem c2245trr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245trr.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2245trl c2245trr (by decide +kernel) c2245trl_closed c2245trr_closed
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 14973443257
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc3cc0ffc0ccf0230f80f30c0b0c1300b00100c0c0c0307302
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 14973443277
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff0f303ff03330f803303cf3023008302c30403030300c1c008f02
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 14973443297
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff03ccc3ec0cf0f3cc08c020c080c100c0c0cc304f02
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 14973443337
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc0c100c000c3030302
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 14973443377
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c0c0c030403e
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 14973443457
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc0c100c0c3cf004302
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 14973443477
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff0f303ff033fc08c3e03cf302f008302c30403030f00c13008f02
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 14973443497
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0bc020c0b0c100c0c3c0304c02
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303ffc33fc08c3ec0cc0f3
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 14973443537
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fc3ff00fc00c03f030f0cfc
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fcffe0c08c3e33f80f3
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 14973443577
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff3ff8cfe0ff80f330f80c10c08cfc00c0c3c3ff00fe
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 14973443597
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f80f3030403030f0302
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 16253451217
noncomputable def c2257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d0cc3430c10cf043fc130fc0cff0000c0c030303c000c1
noncomputable def c2257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc00f3033cc00ff0ccf80f3e00c08303e00cf83f3e
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2257t⟩
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tl.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tr.values = true := by
  decide +kernel
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 21373443217
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff80f30fcc30230f80c100c03f00f04cfe
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 22653443217
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffe03cc3f30c08c3e00c00c10f04cfe
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 2179843257
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c08c3023000803c1c0f040302c030700010030400f0000c0c0303003030c1
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c30cf00fcc00f3c03cf03f33c0cf00330c0cc030ec3c08cf02c0c3bf033
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0ccc00), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 2179843457
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330230f040302cc304c0c10c30403c1cc00700f0300f0c030000c30030003c000c1
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cf0c03c03f330fcf300f003cc030e30c3b3f0203c083f0230038c0f3
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 2183043217
noncomputable def c2262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30e03cccc100c30300304302
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2262t⟩
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  decide +kernel
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 2186243217
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c30e03cc00f330430200c303003040c2
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 2189443217
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30e03cccc100c30300304302
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 2195843217
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30430c1333c0c3f033fc0c33033cc00c30000c0c030330c0c0f0
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c0cf30c03c3c0f00c380f0e0cf043fc100c0800f3
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 2199051217
noncomputable def c2266tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab50b5ad7a2ad400035e8ab5001ad7a2ad40d6b5e8336c01ea780cdb0d7a9e000000000600cd40000180ab500000600cdb2d7a9e0
noncomputable def c2266tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19a3d4dd65b56ad6bd21019a3d62d54066af58b556d5a000f485b56806bd21000137620640000f58819019a000f485b568d6bd21
noncomputable def c2266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2266tll c2266tlr
noncomputable def c2266trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d5a000103ccda8d7ac36336ab5eb0d8066800040f000da9bb0d8003007ac3600000190c080003b103020001ac40c08cda807ac36
noncomputable def c2266trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x336a000dbadb56ad7a44f019ba9bab8c066807aae3000c3d61b0db56807a44f336a3d4daeccdaaf536bb000d3761b0db568d7a44f
noncomputable def c2266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320339) c2266trl c2266trr
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27564259161) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x2d7a1af401e87ac4dd85ea63d4f5372d6b1ad601ac0018000), (unpackWindows 5 3 5 0x19b56d5a03340030000), c2266t⟩
theorem c2266tll_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tll.values = true := by
  decide +kernel
theorem c2266tlr_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tlr.values = true := by
  decide +kernel
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2266tll c2266tlr (by decide +kernel) c2266tll_closed c2266tlr_closed
theorem c2266trl_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266trl.values = true := by
  decide +kernel
theorem c2266trr_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266trr.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320339) c2266trl c2266trr (by decide +kernel) c2266trl_closed c2266trr_closed
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 2) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27564259161) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 2199059217
noncomputable def c2267tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17358003c2100003c59c640658003c2162d6000f0866b4000018000000000600cb400001805ad000006000000003201
noncomputable def c2267tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30078b2e632801e2164000006430200018b38c08cba00788595b183c5a8b58c60f16a2d01963c5a9356ca0078859
noncomputable def c2267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 873504795181) c2267tll c2267tlr
noncomputable def c2267trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1735800040f63183c41948065800040f62d6000103ccb60f10652631601e2cb8cb98078b2e01963c419496c60f10652
noncomputable def c2267trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32e6000d78d6c580035e36316000d78d8c600785c3000c3c596eccb600785c35b1801e170c06580789db
noncomputable def c2267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320083) c2267trl c2267trr
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1564844985134) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c580018000), (unpackWindows 11 3 5 0x65cd8c62d8c32d8b9ad8c5ad8b62d6032c0030000), c2267t⟩
theorem c2267tll_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tll.values = true := by
  decide +kernel
theorem c2267tlr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tlr.values = true := by
  decide +kernel
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 873504795181) c2267tll c2267tlr (by decide +kernel) c2267tll_closed c2267tlr_closed
theorem c2267trl_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trl.values = true := by
  decide +kernel
theorem c2267trr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267trr.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320083) c2267trl c2267trr (by decide +kernel) c2267trl_closed c2267trr_closed
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 2) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1564844985134) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 2199067217
noncomputable def c2268tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa416000f0840000f167190196000f0866b4000018000000000600cb4000018082d000006000000003201
noncomputable def c2268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d2001e2cb800062ce302000c01e2cb96c58f16a4d32e83c59d058ba0f1674101963c5a9340000064302
noncomputable def c2268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909277217) c2268tll c2268tlr
noncomputable def c2268trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5cd6000103c065800040fa416000103ccba007885a62e601e2cb8065e2ce6525b178b399498ba007885a
noncomputable def c2268trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x62e6000d78d74800035e332e6000d78c06580789db000c3c596eccb60f165bb62d83c596ed6c580789db
noncomputable def c2268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320083) c2268trl c2268trr
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874428992302) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c580018000), (unpackWindows 13 3 5 0x317432e8c5cccb9ae9062d865b1735d20b5b16032c0030000), c2268t⟩
theorem c2268tll_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268tll.values = true := by
  decide +kernel
theorem c2268tlr_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268tlr.values = true := by
  decide +kernel
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909277217) c2268tll c2268tlr (by decide +kernel) c2268tll_closed c2268tlr_closed
theorem c2268trl_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268trl.values = true := by
  decide +kernel
theorem c2268trr_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268trr.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320083) c2268trl c2268trr (by decide +kernel) c2268trl_closed c2268trr_closed
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 2) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874428992302) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 2199075217
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3007492e00000190c08000524c3025c203a4a0f40658e9283d32e03a4a0f61080e9283d5bd6000e8840000e926190196000e885eb4000018000000000600cb400001800000000c8060f58003a21
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c1e000d74e10780035d3842001d1f2ccb800747cb5c2001d1f2ccb780035d3000c3a496ce0f5800040f000c000d64c065800040f5c1e01d24ba107807492e5bd6000103c06580747cb
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 873892104494) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a480018000), (unpackWindows 11 3 5 0x108417081970841eb83ccb7c1eb5bd6032c0030000), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 873892104494) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 2199099217
noncomputable def c2270tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x197294a4d4cb6ca52935000d294a4b57158003b216c56000ec840035a9292d00003b51c640004a5271900014949c662b4000018000000000600cb400001800000000c8040658003b21
noncomputable def c2270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12938c080005a8e3026b5a3b525140658ed49455b5a3b5251400000643025b5b6a4a4d5ad6d25293532db6a4a4d4cb6d2529356b5b294a4d4065d2529355b5b494a4d5ad6da92935
noncomputable def c2270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569485826357) c2270tll c2270tlr
noncomputable def c2270trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5b2949b2c065d2526cb32db2949b2c0030ed45bb01972949b2d6d6ca526cb000d29496edb15800040f000c000d64c065800040f32e201da8b9ad88076a2e5c56000103c00352525bb
noncomputable def c2270trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x32e2000d76dad880035db5b5a01da34dad68ed46cb019601da34dad680768d332da3b51b2d6d6da926cb6b5b6a49b2c065da926cb5b5b4949b2dad6d2526cb32db6a49b2d6d68ed46cb
noncomputable def c2270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 873709512395) c2270trl c2270trr
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805792302) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d876a5a92a4a529480018000), (unpackWindows 10 3 5 0x1ad899716b5ab6b4cb6b62b5c56032c0030000), c2270t⟩
theorem c2270tll_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tll.values = true := by
  decide +kernel
theorem c2270tlr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tlr.values = true := by
  decide +kernel
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569485826357) c2270tll c2270tlr (by decide +kernel) c2270tll_closed c2270tlr_closed
theorem c2270trl_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270trl.values = true := by
  decide +kernel
theorem c2270trr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270trr.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 873709512395) c2270trl c2270trr (by decide +kernel) c2270trl_closed c2270trr_closed
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 2) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805792302) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 2199107217
noncomputable def c2271tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5b4952515b16d2549455c56000ec85b158003b2101974952514000525471900003b51c662b4000018000000000600cb400001800000000c8040658003b21
noncomputable def c2271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22d88076a2e32e32a4a8d80035a92a2e000c01da8b8cb88076a2e00012a38c080005a8e3025c5a3b52515b168ed494500000190c080034a92a2e
noncomputable def c2271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27261749573) c2271tll c2271tlr
noncomputable def c2271trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22d8d2546cb32e23b51b2c00352545bb000c3b516eccb8d2546cb5c56000103db15800040f32e36a4a8da2d8da92a360196000103c0030003593
noncomputable def c2271trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcb880035db8b62000d76c06580768d35c5a01da34db1680768d301976a4a34d716da928d301972a4a34d716ca928d36c5b2a4a34db16da928d3
noncomputable def c2271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394594035403) c2271trl c2271trr
noncomputable def c2271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394656680502) c2271tl c2271tr
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d876a5254b5252a480018000), (unpackWindows 9 3 5 0x45b132e2d8b5716b62b5c56032c0030000), c2271t⟩
theorem c2271tll_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tll.values = true := by
  decide +kernel
theorem c2271tlr_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tlr.values = true := by
  decide +kernel
theorem c2271tl_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27261749573) c2271tll c2271tlr (by decide +kernel) c2271tll_closed c2271tlr_closed
theorem c2271trl_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271trl.values = true := by
  decide +kernel
theorem c2271trr_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271trr.values = true := by
  decide +kernel
theorem c2271tr_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394594035403) c2271trl c2271trr (by decide +kernel) c2271trl_closed c2271trr_closed
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394656680502) c2271tl c2271tr (by decide +kernel) c2271tl_closed c2271tr_closed
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c2272M : Machine 4 := unpackMachine4 2199115217
noncomputable def c2272tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x32016dda81ad6b5f86dda85ad6b5f86dda80006b5f8049a85ad7eae86dda8000035f86dda800d6b5f8049a800d7eae8000dc5afda7e0049a80007eae8000dc00fda7e00000000000180019a8000001806dda800000180000dc1afda7e0049a81ad7eae8
noncomputable def c2272tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x64302000061fb4ff71000065fb4ff71000cd1afdac5d00000f57da849000cd00fdac5d000cd5afdac5d0024d1afd5f21336ed5ad6bf210024d00fd5f21336ed00d6bf21000cd00003f21336ed00003f21336ed0006bf21336ed1ad6bf210024d5afd5f21
noncomputable def c2272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 16623641) c2272tll c2272tlr
noncomputable def c2272trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x24d1afda43f000065fb58e370024d00fda43f0000600003693000cd0000040f336ed0000040f000061fb58e37000121fabed36019b71ad7ed36019b75ad7ed36019b70007ed3600000afb5030200000f69fe91a000060007ed36019b700d7ed36000125fabed36
noncomputable def c2272trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x19b75afd56fb019b700fd56fb019b71afd56fb000121fb4f6fb000cd5fabebeb019b7000036fb000125fb4f6fb000cd0007ebeb336ed1ad7e457336ed5ad7e457336ed0007e4570000600fda6c300006f57da6c3336ed00d7e457000cd1fabebeb
noncomputable def c2272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2531262309439) c2272trl c2272trr
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 531956482) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 4 5 0x5fabe1fabe5ad7e1ad7e00d7e0007ef57da5afda1afda00fda5afd51afd500fd55fb4f1fb4f5ad6b1ad6b00d6b0006b0000300000), (unpackWindows 7 4 5 0x19b700012336ed0024d000cd0000600000), c2272t⟩
theorem c2272tll_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272tll.values = true := by
  decide +kernel
theorem c2272tlr_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272tlr.values = true := by
  decide +kernel
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 16623641) c2272tll c2272tlr (by decide +kernel) c2272tll_closed c2272tlr_closed
theorem c2272trl_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272trl.values = true := by
  decide +kernel
theorem c2272trr_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272trr.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2531262309439) c2272trl c2272trr (by decide +kernel) c2272trl_closed c2272trr_closed
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 3) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 531956482) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 2199139217
noncomputable def c2273tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5cd6000f084003420caad0196000f0856b58003c219ad6000f084000000320100010831c656b4000018000000000600cb400001809ad000006000000f16719
noncomputable def c2273tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b58f16aad5cd63c5aab5735e20caad32e78832ab56b58f16aad000d8832ab56b5e20caad9ad70832ab5735c20caad32e70832ab66b5e20caad
noncomputable def c2273tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560618781357) c2273tlll c2273tllr
noncomputable def c2273tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1aa3c420c4cba8f108315aeb88420c66bae2108315ceb88420c573ac21083101ab88420c56bac21083101ab08420c4cbac2108319aeb08420c4cbae210831
noncomputable def c2273tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6430200010638c096ba80788599aea01e216573a807885901978832b340658f16acd9aea3c420c573a8f1083101970832b34cba8078859
noncomputable def c2273tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1561907497009) c2273tlrl c2273tlrr
noncomputable def c2273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874444319405) c2273tll c2273tlr
noncomputable def c2273trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x32e7084195800362106565ad7084195a6b5c2106565cd70841958cb98078b2e000d084195a6b58078b2e000c01e2cb96b58078b2e5cd601e2cb8065c210656
noncomputable def c2273trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x65800040f5ad6000103e6b58f106565cd63c41958cb98f1065632e788419580658f106565ad7884195a6b5e2106565cd788419596b58f10656
noncomputable def c2273trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27349026390) c2273trll c2273trlr
noncomputable def c2273trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ad7884170d735e2105c35cd7084170ccb9c2105c35ad7884170c0030f165bb5ad7084170c065e2109b3000c000d64c065c2109b3000d08316ee6b5c2105c3
noncomputable def c2273trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b580035e332e6000d78d73580785c3019601e276d6b580035e332e63c4170d6b580785c35ad63c4170e6b58f105c35cd63c4170e6b580785c3
noncomputable def c2273trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874531325379) c2273trrl c2273trrr
noncomputable def c2273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909262863) c2273trl c2273trr
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103604994) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf03c587886210842108300018000), (unpackWindows 7 3 5 0x65cd735cd6b5ad6032c0030000), c2273t⟩
theorem c2273tlll_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tlll.values = true := by
  decide +kernel
theorem c2273tllr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tllr.values = true := by
  decide +kernel
theorem c2273tll_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560618781357) c2273tlll c2273tllr (by decide +kernel) c2273tlll_closed c2273tllr_closed
theorem c2273tlrl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tlrl.values = true := by
  decide +kernel
theorem c2273tlrr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tlrr.values = true := by
  decide +kernel
theorem c2273tlr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1561907497009) c2273tlrl c2273tlrr (by decide +kernel) c2273tlrl_closed c2273tlrr_closed
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874444319405) c2273tll c2273tlr (by decide +kernel) c2273tll_closed c2273tlr_closed
theorem c2273trll_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trll.values = true := by
  decide +kernel
theorem c2273trlr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trlr.values = true := by
  decide +kernel
theorem c2273trl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27349026390) c2273trll c2273trlr (by decide +kernel) c2273trll_closed c2273trlr_closed
theorem c2273trrl_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trrl.values = true := by
  decide +kernel
theorem c2273trrr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trrr.values = true := by
  decide +kernel
theorem c2273trr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874531325379) c2273trrl c2273trrr (by decide +kernel) c2273trrl_closed c2273trrr_closed
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909262863) c2273trl c2273trr (by decide +kernel) c2273trl_closed c2273trr_closed
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 2) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103604994) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 2199147217
noncomputable def c2274tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c59c6400031cc71900016731c666b4000018000000000600cb4000018082d000006000000003201
noncomputable def c2274tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32e6c732ab615831ccaad9d60c732ab4d5831ccaadac16000f0857358003c21000cc732ab575831ccaad
noncomputable def c2274tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27246214177) c2274tllll c2274tlllr
noncomputable def c2274tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e76732ab675859ccaad32e76732ab575859ccaad9ae6c732ab400359ccaad35616732ab615859ccaad
noncomputable def c2274tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32eb6731d0573ab1cc74101ab6731d066bab1cc74101aac731d04cbab1cc74182eac731d06b0ab1cc741
noncomputable def c2274tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661229054637) c2274tllrl c2274tllrr
noncomputable def c2274tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248870251181) c2274tlll c2274tllr
noncomputable def c2274tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac2a3c59d060ba8f167419aea3c59d0406a8f167419aeb6731d06b0ad9cc7415ceb6731d04cba8f16741
noncomputable def c2274tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac163c5ab35735d9ccacd01963c5ab34065d9ccacd0196c732b36b05b1ccacd5cd6c732b36b05d9ccacd
noncomputable def c2274tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596267259713) c2274tlrll c2274tlrlr
noncomputable def c2274tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d6001e2cb97580078b2e856001e2cb80030078b2e00000190c08000398e30200018b38c08d580078b2e
noncomputable def c2274tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ceae63a0ca6bab98e832ac2ae63a0c8cbab98e83282e601e2cba6b98078b2e01aae63a0ca0bab98e832
noncomputable def c2274tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874428992302) c2274tlrrl c2274tlrrr
noncomputable def c2274tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594925083341) c2274tlrl c2274tlrr
noncomputable def c2274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2249180628801) c2274tll c2274tlr
noncomputable def c2274trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac16e639958003398e6560196e63995ab0ae2ce83232eb8b3a0ca0bae2ce8329aeb8b3a0c973ae2ce832
noncomputable def c2274trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd8b3995a0b9b98e6569ae6e63995a758398e6563560e639959758398e6568560e639958cb9b98e656
noncomputable def c2274trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594969613910) c2274trlll c2274trllr
noncomputable def c2274trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e78b3995a75862ce65632e78b3995975862ce656ac178b39959735e2ce65635618b3995a15862ce656
noncomputable def c2274trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x196e63a6cd735800040f000c000d64c065800040f32ea01e216a0ba807885a9aea01e216ab05800040f
noncomputable def c2274trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661238498902) c2274trlrl c2274trlrr
noncomputable def c2274trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27349804630) c2274trll c2274trlr
noncomputable def c2274trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8560c7316ecd5831cc5bb5d60c7316ed735e2ce9b35cd6e63a6cc065e2ce9b3ac178b3a6cc00331cc5bb
noncomputable def c2274trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d6167316ed75859cc5bb856167316ec00359cc5bb32e6c7316ee0b9b1cc5bb9ae6c7316ecd5859cc5bb
noncomputable def c2274trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2703734130107) c2274trrll c2274trrlr
noncomputable def c2274trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32e63c596ee1580f165bb9d603c596ecd580f165bb82e767316ee6b9d9cc5bb000c3c596ed7580f165bb
noncomputable def c2274trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ae6000d78ccb980035e382e6000d78d73580789db9ae63c596ec06580789dbac1601e276d75800035e3
noncomputable def c2274trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248833852859) c2274trrrl c2274trrrr
noncomputable def c2274trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874522658235) c2274trrl c2274trrr
noncomputable def c2274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2956474247603) c2274trl c2274trr
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28691982386) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf03c5b167398eb398c7300018000), (unpackWindows 18 3 5 0x173ad6159aeb05d4cba80d59ae705cccb9ceb08560bac0d582e6bac16032c0030000), c2274t⟩
theorem c2274tllll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tllll.values = true := by
  decide +kernel
theorem c2274tlllr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlllr.values = true := by
  decide +kernel
theorem c2274tlll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27246214177) c2274tllll c2274tlllr (by decide +kernel) c2274tllll_closed c2274tlllr_closed
theorem c2274tllrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tllrl.values = true := by
  decide +kernel
theorem c2274tllrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tllrr.values = true := by
  decide +kernel
theorem c2274tllr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661229054637) c2274tllrl c2274tllrr (by decide +kernel) c2274tllrl_closed c2274tllrr_closed
theorem c2274tll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248870251181) c2274tlll c2274tllr (by decide +kernel) c2274tlll_closed c2274tllr_closed
theorem c2274tlrll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrll.values = true := by
  decide +kernel
theorem c2274tlrlr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrlr.values = true := by
  decide +kernel
theorem c2274tlrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596267259713) c2274tlrll c2274tlrlr (by decide +kernel) c2274tlrll_closed c2274tlrlr_closed
theorem c2274tlrrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrrl.values = true := by
  decide +kernel
theorem c2274tlrrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrrr.values = true := by
  decide +kernel
theorem c2274tlrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874428992302) c2274tlrrl c2274tlrrr (by decide +kernel) c2274tlrrl_closed c2274tlrrr_closed
theorem c2274tlr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594925083341) c2274tlrl c2274tlrr (by decide +kernel) c2274tlrl_closed c2274tlrr_closed
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2249180628801) c2274tll c2274tlr (by decide +kernel) c2274tll_closed c2274tlr_closed
theorem c2274trlll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trlll.values = true := by
  decide +kernel
theorem c2274trllr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trllr.values = true := by
  decide +kernel
theorem c2274trll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594969613910) c2274trlll c2274trllr (by decide +kernel) c2274trlll_closed c2274trllr_closed
theorem c2274trlrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trlrl.values = true := by
  decide +kernel
theorem c2274trlrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trlrr.values = true := by
  decide +kernel
theorem c2274trlr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661238498902) c2274trlrl c2274trlrr (by decide +kernel) c2274trlrl_closed c2274trlrr_closed
theorem c2274trl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27349804630) c2274trll c2274trlr (by decide +kernel) c2274trll_closed c2274trlr_closed
theorem c2274trrll_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrll.values = true := by
  decide +kernel
theorem c2274trrlr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrlr.values = true := by
  decide +kernel
theorem c2274trrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2703734130107) c2274trrll c2274trrlr (by decide +kernel) c2274trrll_closed c2274trrlr_closed
theorem c2274trrrl_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrrl.values = true := by
  decide +kernel
theorem c2274trrrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrrr.values = true := by
  decide +kernel
theorem c2274trrr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248833852859) c2274trrrl c2274trrrr (by decide +kernel) c2274trrrl_closed c2274trrrr_closed
theorem c2274trr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874522658235) c2274trrl c2274trrr (by decide +kernel) c2274trrl_closed c2274trrr_closed
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2956474247603) c2274trl c2274trr (by decide +kernel) c2274trl_closed c2274trr_closed
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 2) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28691982386) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 2199155217
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3007492e00000190c08000524c3025c623a4a2f40658e928bd32e23a4a2f63188e928bd5bd6000e8840000e926190196000e885eb4000018000000000600cb400001800000000c8062f58003a21
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c5e000d74e31780035d38c6201d1f2ccb880747cb5c6201d1f2ccb780035d3000c3a496ce2f5800040f000c000d64c065800040f5c5e01d24ba317807492e5bd6000103c06580747cb
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 873892104494) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a480018000), (unpackWindows 11 3 5 0x118c571899718c5eb8bccb7c5eb5bd6032c0030000), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 2) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 873892104494) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 2202243217
noncomputable def c2276tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x31e01ca0b98f7807282e00000190c080000e5061a000c01ca0b8065800392163d6000e485eb4000018000000000600cb400001800000000c805ef58003921
noncomputable def c2276tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1839420f80c78e5083e031f28420f98f7ca1083e7bdf28420f98f7c21083e7bdf08420f8006421083e000108418c80004a10632031f08420f80064a1083e
noncomputable def c2276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022546478) c2276tll c2276tlr
noncomputable def c2276trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x31f2841f0d8f7ca107c363df0841f0def7c2107c300192841f0c003000359300190841f0d8f5800040f7bde39420f8065800040f7bd6000103c0c7c2107c3
noncomputable def c2276trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18f780035cb7bde000d72d8f780727c37bde01c9f0c0c780035cb7bde3941f0c00600727c300183941f0c0c78e507c363de3941f0c0c780727c3
noncomputable def c2276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128099739587) c2276trl c2276trr
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715720226878) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 9 3 5 0x3def63de063c0063deb63d6032c0030000), c2276t⟩
theorem c2276tll_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tll.values = true := by
  decide +kernel
theorem c2276tlr_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tlr.values = true := by
  decide +kernel
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022546478) c2276tll c2276tlr (by decide +kernel) c2276tll_closed c2276tlr_closed
theorem c2276trl_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276trl.values = true := by
  decide +kernel
theorem c2276trr_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276trr.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128099739587) c2276trl c2276trr (by decide +kernel) c2276trl_closed c2276trr_closed
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715720226878) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 2205443217
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2af50dad6e8abd4d6b5ba2af500036e80270d6ea76011c35ba9d8abd401b5ba011c007a9d8027036ea762af5000018000000000600cf50000180027001ea76011c0dba9d8
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4b753d610022dd4f5840048f53d614d5ed6b74a6357b5add2900223d4f586357806dd294d5e36b74a63578003d29019e000f4a53578003d294d5e01b74a63578dadd29
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2357800050f000c000de4c0004f56483046ad6eacf80006a7ab46019e000143c09a8dbab3e046a36eacf809a807ab3e0001a9eac98003007ab3e046a01eacf809ab5bab3e
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26a3d4dfac09ab7537eb002201eab6c004ea7aadb046a000dfac0088f56c570012dd5b15d357b5ba54f4d5e01e953d3578dba54f00123d5b15c008b756c57
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16083099) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a9e9add0dba00f4dd4c7a9b5ad1b5a01b40018000), (unpackWindows 9 3 5 0x235026a0046357a6af019e00240030000), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16083099) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 2211859217
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff373cd3f370cd00340cd0f34cc103070c1f3c0030c0c0cf00007cc1
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03cf0f330cff3e00cfc33ccfbf020cfb302c0083023c08f3e
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 2211891217
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc10c30433f033fc03ff00c3c03cf0000c0c03003cc0c3f0
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c00f3033cc300f00c08033e0ff0403cd03f340f3e
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 2211939217
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f40c13307cc133c3cf000c3030f0c3c01
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c33e3cfbf3e0c08c3e0ff4ffdfff7c3e
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 2215043217
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c33e03cccc100c30300304302
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 2218243217
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3cf00fccf8cc20cf80f3cc08cc10c080c100c3030c304f02
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 2221443217
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33cff3e03cfcf30cfbcc10c080c100c30303304f3e
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 2227843257
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33d001da5514f40ed58a833d11b562a14f446d58a800003b5626000046d589800000000600cf4000018053d00000600cf40ed58a8
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e890003659429e000ec84067dab1b21429f6ac6c840005ab120133d158da5514f456369540000000c8040678003b21
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1439888271700) c2284tll c2284tlr
noncomputable def c2284trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53d158b1528cf4006c54a53d001b1528cf4562c54a7a1401daaf80035636abe00000190c080005624302000c01daaf9e855636abe
noncomputable def c2284trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10a7c6d5447019e3b5511d0a78ed5447019f1b5511de8500037b3429e000103c0030003793000d6ac5e4de855ab17b3
noncomputable def c2284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070735) c2284trl c2284trr
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2098455058009) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d803b46d51dab6ac40018000), (unpackWindows 7 3 5 0x853c067bd0a53d067a00030000), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1439888271700) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284trl_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284trl.values = true := by
  decide +kernel
theorem c2284trr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284trr.values = true := by
  decide +kernel
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070735) c2284trl c2284trr (by decide +kernel) c2284trl_closed c2284trr_closed
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 2) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2098455058009) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 2227843277
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x190c08cf462f1551d3d18bc55440678003c2100018bc48051460003c21a49e000f0874f40078a5c7a283c5e320cf40078a5c93d000006000000000180a3100000600cf4000018000003c5e2600000003201
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4524000df8c0678f174477e9e3c5d11ccfd62f17ab000c000de4c00362f1793d3f58bc5eac067800040f7a28000d989146000040f000c01e2ef8067de2ad227e9f78ab489e8a0078932452401e2efa927800040f
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98714370) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2f8bc40018000), (unpackWindows 12 3 5 0xd3f467e9e8a22927e9f493c067a28cd3d067a00030000), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 2) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98714370) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 2227843297
noncomputable def c2286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3350ba4d700cd40e935c083503a4d7000000e9379800000000600cd40000180835000006000002e93798
noncomputable def c2286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x441a000e884000526f201019a000e8860d44d7484c335001d21320d4007484c335135d21300000003201
noncomputable def c2286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2255980410304) c2286tll c2286tlr
noncomputable def c2286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19a000103c0034d749b66a2135d26d800300749b6441b49ae884000006430200013790c09a8800749b6
noncomputable def c2286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a2149adb4c066ae9343f6a20000db4d106ae9342f000c000da4c003526f693441a3a4d0bc0668e9343f
noncomputable def c2286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1169975936015) c2286trl c2286trr
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27601058337) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9ae801d17498e93a4df49ac0018000), (unpackWindows 7 3 5 0xd44110680cd835066a00030000), c2286t⟩
theorem c2286tll_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tll.values = true := by
  decide +kernel
theorem c2286tlr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tlr.values = true := by
  decide +kernel
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2255980410304) c2286tll c2286tlr (by decide +kernel) c2286tll_closed c2286tlr_closed
theorem c2286trl_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286trl.values = true := by
  decide +kernel
theorem c2286trr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286trr.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1169975936015) c2286trl c2286trr (by decide +kernel) c2286trl_closed c2286trr_closed
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 2) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27601058337) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 2227843357
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3004f01cc330cccf330f0cfc333000c303003c300c
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fccc0f3c3c03e0cf8fc133043c10c080f3
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 2227843397
noncomputable def c2288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c2288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8fc1ff043023307cc1f3333cc03043c1
noncomputable def c2288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2288tll c2288tlr
noncomputable def c2288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f333cfcf30cccf33fcf8c33f0cff33
noncomputable def c2288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3cf0fffccc0ff03ff0f
noncomputable def c2288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2288trl c2288trr
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288tll_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tll.values = true := by
  decide +kernel
theorem c2288tlr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tlr.values = true := by
  decide +kernel
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2288tll c2288tlr (by decide +kernel) c2288tll_closed c2288tlr_closed
theorem c2288trl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288trl.values = true := by
  decide +kernel
theorem c2288trr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288trr.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2288trl c2288trr (by decide +kernel) c2288trl_closed c2288trr_closed
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 2227843557
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc030703cccf30fc03c30f000c3030ccc33f0
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cc0f3c3cccf0cf80f30f04fc10c083f3
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 2227843597
noncomputable def c2290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc303cccf00f000c3030ccc30f0
noncomputable def c2290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f073fc33f3cfc0ff00c1
noncomputable def c2290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2290tll c2290tlr
noncomputable def c2290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cfcf30fcff3e0c0833e3cf80f3
noncomputable def c2290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f303fc0f3c3cccf
noncomputable def c2290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2290trl c2290trr
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tll_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tll.values = true := by
  decide +kernel
theorem c2290tlr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tlr.values = true := by
  decide +kernel
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2290tll c2290tlr (by decide +kernel) c2290tll_closed c2290tlr_closed
theorem c2290trl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trl.values = true := by
  decide +kernel
theorem c2290trr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trr.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2290trl c2290trr (by decide +kernel) c2290trl_closed c2290trr_closed
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 2231043217
noncomputable def c2291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc133fc000c10c304ccf0000c0c030303c0c3f0
noncomputable def c2291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f033cc300f0cc3c0f3e0ff04030200cf800f3
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2291t⟩
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tl.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tr.values = true := by
  decide +kernel
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 2234243257
noncomputable def c2292tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30400c1c0304c00c000c0c030003c30001
noncomputable def c2292tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c080f02c3c0b0302c0f04c00200c08c302
noncomputable def c2292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c2292tll c2292tlr
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c030fc0c3f03f3c03cc03f30c03ff0330c0ccf033c0cfb0cc233308033ec00cc00f3
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0ccc00), c2292t⟩
theorem c2292tll_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tll.values = true := by
  decide +kernel
theorem c2292tlr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tlr.values = true := by
  decide +kernel
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c2292tll c2292tlr (by decide +kernel) c2292tll_closed c2292tlr_closed
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 2234243457
noncomputable def c2293tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c1300f330010030400f0000c30030300c300f0
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f02ccc080f020fc080302cc30403c130f043302
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c2293tll c2293tlr
noncomputable def c2293trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f300cf8c33e003cf3cc2cc3080cc20f308c03e
noncomputable def c2293trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cc30f0c33f300f30fccc00f0c03c030f
noncomputable def c2293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2293trl c2293trr
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c2293t⟩
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tll.values = true := by
  decide +kernel
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tlr.values = true := by
  decide +kernel
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293trl_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trl.values = true := by
  decide +kernel
theorem c2293trr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293trr.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2293trl c2293trr (by decide +kernel) c2293trl_closed c2293trr_closed
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 2) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 2237443217
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0400c10c304c3f0000c0c030303c0cff0
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c300f0cc3c00f300c08033e03cf80cf3
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 3456643217
noncomputable def c2295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3ccc33fc0b033f0cf302f008302c304030c0040c13008f02
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2295t⟩
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  decide +kernel
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 4736643217
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc0ff0cc03330cc0f33c08302cc0b0c100c00c1c00bf02
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 8576643237
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f03040300030302
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 8576643277
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33f0cc0f3000830200c000c0304033
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 8576643337
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f03040300030302
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 8576643357
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc33030400200c000c0004302
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 8576643377
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33f0cc0f3000830200c000c0304033
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 8576643397
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30cfc3303cc30200c000c0304033
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 8576675437
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0c080f3003c0c100c0c3000f00cd
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 8576691437
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c0cd0c080f33cc003c00c0c300cc00c1
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 8576699437
noncomputable def c2305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f0f3000c0c30f0c3f30
noncomputable def c2305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d0c040c10037c0d
noncomputable def c2305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c2305tll c2305tlr
noncomputable def c2305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc33f0cc3023337ccd0008033
noncomputable def c2305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3fcf3fccc0f333ccc0f
noncomputable def c2305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2305trl c2305trr
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305tll_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tll.values = true := by
  decide +kernel
theorem c2305tlr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tlr.values = true := by
  decide +kernel
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c2305tll c2305tlr (by decide +kernel) c2305tll_closed c2305tlr_closed
theorem c2305trl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305trl.values = true := by
  decide +kernel
theorem c2305trr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305trr.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2305trl c2305trr (by decide +kernel) c2305trl_closed c2305trr_closed
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 8576707437
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c30203cc0c100c0c3000f00cd
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 8576715437
noncomputable def c2307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00f0c3c0304f3000c0c30f0c3f30
noncomputable def c2307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3ccf30c0833303ccc0f
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2307t⟩
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  decide +kernel
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 8576771437
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30403c0cf03f000c0c3033c0ff0
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c0f303f43fd0c083f3
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 8576779437
noncomputable def c2309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c0f30ff43020fcc3c10cf00c13fc003030c0cf000f00fd
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2309t⟩
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  decide +kernel
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 8576787437
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0f033c0f30c083c2303c03c030433000c0c303cc00fd
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 1) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 8576795437
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf03cc3fd0c083f3030403c0cf0cf000c0c303fc00fd
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 8586243457
noncomputable def c2312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f00ccc33f0cc0020c08c0100c003c030400e
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2312t⟩
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  decide +kernel
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 8595843457
noncomputable def c2313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03cc0c100c003c3004302
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2313t⟩
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  decide +kernel
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 8599043457
noncomputable def c2314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3303cc330038033f0cc0c1000800100c003c3004302
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  decide +kernel
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 8605443457
noncomputable def c2315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc33030430200c003c300400e
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  decide +kernel
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 8618243457
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c304c020c08c0100c003cc0f00c1
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cf033fc0803ec0f8c33
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 8627843457
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13c040c1330433c00c00f000f0c01
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f30c0803e0cf83f3
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 8631043457
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e03cc0c100c003c3004302
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 8634243457
noncomputable def c2319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03cc00f030430200c003c30040c2
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2319t⟩
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  decide +kernel
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 8637443457
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e03cc0c100c003c3004302
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 8576643477
noncomputable def c2321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3ccc33fc0b033f0cf3023008302030403000f303cc304f02
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2321t⟩
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  decide +kernel
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 8576643537
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f03cc3f33c3c0c10f0403c00c00f00cf0302
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 8576643557
noncomputable def c2323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f030403000f0302
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2323t⟩
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  decide +kernel
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 8576643577
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f3003c30200c003c03040c2
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 8576643597
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f030403000f0302
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 9856651217
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f00340300304302
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 9856667217
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33f0cc0f3000830200c00c10034033
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 9856691217
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f00340300304302
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 9856699217
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc33003400200c00010304302
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 9856707217
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc33f0cc0f3000830200c00c10034033
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 9856715217
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30cfc3303cc30200c00c10034033
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 9856731277
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b03d03f70fd03070c100c0c30303003d
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cc033cc08f02fc08c33
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 9856731297
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40c100c0c3030330c1
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cf033cc08f02fc08c33
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 9856731337
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fd0c080f330300c100c0c30003003d
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 9856731397
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03cc00f30cc30200cfc3303f40c100f4c0c00c0c300004002
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 9856731477
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b03d03f70fd03070c100c0c3030f003d
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cc0f3c3cf033cc08f02fc08c33
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 9856731537
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc03040fc33f03fc0fc0ff000c0c3033c0c3c
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f3303cccf0ff430200f433d03f40f3
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 9856731597
noncomputable def c2338tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf0c3c3fc3ff0f0f3f3033c3c3000c0c303cc3cf0
noncomputable def c2338tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4f3df0f433dfcf40c100f7ffcf3f0ffc0c04c3d
noncomputable def c2338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2338tll c2338tlr
noncomputable def c2338trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333ccf33f0cc333fccc30200cfffd0ff4ffd0008c33
noncomputable def c2338trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3fc0f3c3fff30fccff3303ff0f
noncomputable def c2338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2338trl c2338trr
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2338t⟩
theorem c2338tll_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tll.values = true := by
  decide +kernel
theorem c2338tlr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tlr.values = true := by
  decide +kernel
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2338tll c2338tlr (by decide +kernel) c2338tll_closed c2338tlr_closed
theorem c2338trl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338trl.values = true := by
  decide +kernel
theorem c2338trr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338trr.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2338trl c2338trr (by decide +kernel) c2338trl_closed c2338trr_closed
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 9875939217
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e03cc03d00c0c010304302
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 9907939217
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d33043c13f04f0100c00f030040c1
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333c0f30c0803e0cf83f3
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 9856747217
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0f3c3ccc33fc0b033f0cf302300830200f403003070c1c0f4f02
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 9856771217
noncomputable def c2342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f03cc3f33c3c03d0cf40c100c00f00f04302
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2342t⟩
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  decide +kernel
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 9856779217
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f00f40300304302
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 9856787217
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc3300ccc3303cc0020c080c100c000100f40c2
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 9856795217
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f00f40300304302
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 11155843217
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f0c08030030400e
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 11159043217
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303c03330cfc33000830200c0001030400e
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 11171867217
noncomputable def c2348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e03cc0cd00c0c300304302
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2348t⟩
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  decide +kernel
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 11171891217
noncomputable def c2349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c30200f80f33cc00c100c0c300cc00cd
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2349t⟩
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  decide +kernel
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 11171947217
noncomputable def c2350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3303cc3e0c0803ef0f80fd33f7c3000c0c300307cfd
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  decide +kernel
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 11171971217
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c10f043f000c0c3033c0ff0
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c0f30c0803e0cf83f3
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 11171987217
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e03ccc0f03f430200c0c3003043c2
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 11187843217
noncomputable def c2353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f03cc3f33c3c30200f80c100c00f00f0433e
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2353t⟩
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  decide +kernel
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 11191043217
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3ccc0f0c08030030403e
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 14976651237
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc3fcc08f0203cf0c1333700c00c3c300304302
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 14976651257
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008ccdf33400200040c100c3c30c0330c1
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cc033cc08f02fc08c33
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 14976651277
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023337ccd00080c100c3c30c0330c1
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf0200cfc33
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 14976651337
noncomputable def c2358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc0cd3334302003300c00c0c30f0c00c1
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2358t⟩
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  decide +kernel
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 14976651377
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080c100c3c30c0330c1
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf033cc08f02fc08c33
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 14976651477
noncomputable def c2360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023337ccd30080c100c3c30c0f30c1
noncomputable def c2360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf02c0cfc33
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2360t⟩
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tl.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360tr.values = true := by
  decide +kernel
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 14976651537
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0fc303c00c3c3033c3c3c
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f330fccff0f3430203043c133340f3
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 14976651577
noncomputable def c2362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd00f303c00c0c30f0c00c1
noncomputable def c2362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0f300ff03fc308cc2cc08f0203080f3
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2362t⟩
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  decide +kernel
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 14976659217
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008ccdf33400203070c100c3c30000700d
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cc033cc08f02fc08c33
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 14979867217
noncomputable def c2364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ccc3f3c0b00e03ccccd0c080c100c3c30c307302
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2364t⟩
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  decide +kernel
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 14983067217
noncomputable def c2365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bccd000b00203070c100c3c300004ccd
noncomputable def c2365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cc0333c0bf02c038c33
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2365t⟩
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  decide +kernel
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 14986267217
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f3340020c0b0c100c3c300304ccd
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc0b00e00cfc33
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 14989467217
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0bccd0c0b0c100c3c300304ccd
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc0b00e00cfc33
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c2368M : Machine 4 := unpackMachine4 14995867217
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc302003b00e03040cd00c0c30f0c0ccd
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 14999067217
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00bccd000bc0dc034c0d33370c1f0040c1c004030f0c0001300400d
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3ccc3300cf033f0ccc0e003b00e3c0bc020c0b302fc0bc0e
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 15002267217
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302f334c02f00b0c100c3c300304ccd
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf0333c0bf02c038c33
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 15005467217
noncomputable def c2371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330ff00e30cfc333337ccd00c3c300304302
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2371t⟩
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  decide +kernel
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 15011867217
noncomputable def c2372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3cc03ecc08f02c0f8ccd03370cd030403030c3c30c304302
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2372t⟩
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  decide +kernel
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 15015067217
noncomputable def c2373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc3fc0f8f0200f80f30c0b0c13334c0100c3c300307302
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2373t⟩
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  decide +kernel
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 15018267217
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f334c020c0b0c100c3c300304ccd
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc0b03ec0cfc33
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 15021467217
noncomputable def c2375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3ccc33fc0b03ef0cf302f334302c304030f0c00c13334f02
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2375t⟩
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  decide +kernel
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 15031067217
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd0cf3433c10c3040cc10ff04f3f03ffc0f0f0000c0f0303f3c000c1
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f0fcfc0cf333ff800f30c0fcc0fe333f8033e00c08c03e03cf8c3fe
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 15034267217
noncomputable def c2377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cd333430203070c100c0c30f0c00cd
noncomputable def c2377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff0f300ff03f00fb03e030b0c233080f3
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2377t⟩
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  decide +kernel
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 15037467217
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f03cccf3f3cfccd0c080c100c3c30333703e
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 14976675217
noncomputable def c2379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03fc0fc0f3cc08f02c3ccccd03370cd030403030c3c30c304302
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2379t⟩
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  decide +kernel
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 14976691257
noncomputable def c2380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30203cc0c100c3c300c30ccd
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2380t⟩
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  decide +kernel
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 14976691277
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x303e5dda41888073e35000c3e5dda4daa0003e350000000c8040688003e35c6a8000f8d418d007cbd0003039f351006d007cbd0d51a00014300000000180345a00006035468000180000c01f351311680039f0
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x188807c6df00303e5e2ef1aa00036cf36a80001a3d294800048301a20001a3c00300038935192000120c18d0073a726a8c000120c00072eec6200000190c0800072eec1a01b4000e9c8c948000483
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2805955822338) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7c1f2e01cc0018000), (unpackWindows 15 3 5 0xc6806d0018c6a86d5018880d1d51b46a929499295192d5180030000), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2805955822338) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 14976691297
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30203cc0c100c3c300c30ccd
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 14976691337
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f330fcf3f3f34302ff300c133340f3
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 14976691357
noncomputable def c2384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c2384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3f34f0dfc34ccd0034c0dff300010307c0d
noncomputable def c2384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2384tll c2384tlr
noncomputable def c2384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf33fccc0f330cfc33000830200cc333
noncomputable def c2384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2384trl c2384trr
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384tll_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tll.values = true := by
  decide +kernel
theorem c2384tlr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tlr.values = true := by
  decide +kernel
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2384tll c2384tlr (by decide +kernel) c2384tll_closed c2384tlr_closed
theorem c2384trl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384trl.values = true := by
  decide +kernel
theorem c2384trr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384trr.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2384trl c2384trr (by decide +kernel) c2384trl_closed c2384trr_closed
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 14976691397
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0334ccdf337fcc3c33f0cf3300c1
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccc0f3f3cfc330c0803330ccf33
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f00fcc3ff0fff3f
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 14976691437
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3cf3f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3f03cc3f33cfcfcdff37ccd0304ccd0f34302
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 14976691477
noncomputable def c2387tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1a8efa9f50006b6a44b149c00d9386a366a7d40003380d180000000c00b240003006890000c0001833912c
noncomputable def c2387tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x95ace88dd2569fa237445ace88dd1d95f5b3681910cecda1d9433b3681917d6cda1169fa2374
noncomputable def c2387tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 88561151832) c2387tlll c2387tllr
noncomputable def c2387tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x5277ef66a149ef659a8c27bd966a149d9659a82d35b3b60149c3659a8c270d966a309d9659a8
noncomputable def c2387tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x95a003389462c00ce2545a003389400000c40176566a7f01a7433a5cc69d7d69730002034401
noncomputable def c2387tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 208808958376) c2387tlrl c2387tlrr
noncomputable def c2387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 48535235968) c2387tll c2387tlr
noncomputable def c2387trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2351966a9d69d3b3a255a756ce8958d40d9aa7656aa7d68d0065b3811462f3b6a4d45aa9f5a35a76a7e895
noncomputable def c2387trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x765a9fc16864400da3a76500368e80003106028d4bd9aa765c2f66a9d8d47efaa74000d10602
noncomputable def c2387trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 162161650333) c2387trll c2387trlr
noncomputable def c2387trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x680d2c4e56800090f0060032c4c62c00090f6a33b35289a8d6cd4a2191ced6aa916800090f
noncomputable def c2387trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x8d47d69f3d1696cddb78d40ce9f3e5c2faa77f8d466a9dfe5c19aa77f8d4bea9dfd168ecddb7
noncomputable def c2387trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 26562007863) c2387trrl c2387trrr
noncomputable def c2387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 114062513314) c2387trl c2387trr
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 418177093) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 2 6 0x5b33b37efcedbea66ace0a9fbd96590d97d60ce80d003000), (unpackWindows 11 2 6 0x9707656a369d95a45a8d419118b006000), c2387t⟩
theorem c2387tlll_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tlll.values = true := by
  decide +kernel
theorem c2387tllr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tllr.values = true := by
  decide +kernel
theorem c2387tll_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 88561151832) c2387tlll c2387tllr (by decide +kernel) c2387tlll_closed c2387tllr_closed
theorem c2387tlrl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tlrl.values = true := by
  decide +kernel
theorem c2387tlrr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tlrr.values = true := by
  decide +kernel
theorem c2387tlr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 208808958376) c2387tlrl c2387tlrr (by decide +kernel) c2387tlrl_closed c2387tlrr_closed
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 48535235968) c2387tll c2387tlr (by decide +kernel) c2387tll_closed c2387tlr_closed
theorem c2387trll_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trll.values = true := by
  decide +kernel
theorem c2387trlr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trlr.values = true := by
  decide +kernel
theorem c2387trl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 162161650333) c2387trll c2387trlr (by decide +kernel) c2387trll_closed c2387trlr_closed
theorem c2387trrl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trrl.values = true := by
  decide +kernel
theorem c2387trrr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trrr.values = true := by
  decide +kernel
theorem c2387trr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 26562007863) c2387trrl c2387trrr (by decide +kernel) c2387trrl_closed c2387trrr_closed
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 114062513314) c2387trl c2387trr (by decide +kernel) c2387trl_closed c2387trr_closed
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 418177093) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 14976691497
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33cc30203cfcf33337f3c030433c00c3c303cf3ccd
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 14976691537
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cf0f033c33f3cf00fc3f3000c3c3003c3ff0
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fccc3f3cfcfcd0c083c1fff00c133340f3
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 14976691557
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0f33334fcd0c083f3
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 14976691577
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf000c13ffc0f3f00ffc0033c3f3c0f0f00f3c00f30000c0f0300c3c033f0
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f00cfc0cf30c0fc333f033083fcd00c0833cd0c33403cd03f3400f3
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 14976691597
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0f33334fcd0c083f3
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 14976699217
noncomputable def c2393tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19708420d4cb6c210835000d28420b5ad68003925000d08420b4003007282d0196000e494000421071900003941c65ad4800018000000000600cb480001800000000c8056d68003925
noncomputable def c2393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad6807283500000190c08cb680728355b5a39420d5ad68e508355b5a01ca0d5ad6ca10835019639420d4cb6ca108356b5b08420d4065ca108355b5b28420d4cb68e50835
noncomputable def c2393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569477167157) c2393tll c2393tlr
noncomputable def c2393trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad6c2106c301972841b0ccb6c2106c3000c39416ec065c2106c35b5b0841b0c0030003593000d08416ed6d6800048f00012838c08065800048f6b5a000123c0034a105bb
noncomputable def c2393trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d680036cb6b5a000db2dad680726c332da01c9b0d6d680726c332da000db2d6d68e506c36b5a3941b0c0658e506c35b5b2841b0dad6ca106c332da3941b0c06580726c3
noncomputable def c2393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 873700853443) c2393trl c2393trr
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69264130) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 6 3 5 0x1ad6adad32da032c0030000), c2393t⟩
theorem c2393tll_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tll.values = true := by
  decide +kernel
theorem c2393tlr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tlr.values = true := by
  decide +kernel
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569477167157) c2393tll c2393tlr (by decide +kernel) c2393tll_closed c2393tlr_closed
theorem c2393trl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393trl.values = true := by
  decide +kernel
theorem c2393trr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393trr.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 873700853443) c2393trl c2393trr (by decide +kernel) c2393trl_closed c2393trr_closed
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69264130) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 14983107217
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30e03ccccd00c3c300304302
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 14986307217
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f030830e03cc0cd3337c3000c0c300304302
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 14989507217
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30e03ccccd00c3c300304302
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 14995907217
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30430cd3f3c0f3f03ffc0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc0cf30c0fc3c3f00c380f0e0cf343fcd00c0800f3
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 14999107217
noncomputable def c2398tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5b4952515b16d2549455c5a000ec95b168003b2501974952514000525471900003b51c662d4800018000000000600cb480001800000000c8040658003b25
noncomputable def c2398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22d8ca92a3632e36a4a8d80035a92a2e000c01da8b8cb8ca92a3600012a38c080005a8e3025c5a3b52515b168ed494500000190c080034a92a2e
noncomputable def c2398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27261749573) c2398tll c2398tlr
noncomputable def c2398trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22d8d2546cb32e23b51b2c00352545bb000c3b516eccb8d2546cb5c5a000123db16800048f32e201da8da2d88076a360196000123c0030003593
noncomputable def c2398trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcb880036db8b62000db6c06580768d35c5a01da34db1680768d301976a4a34d716da928d301972a4a34d716ca928d36c5b2a4a34db16da928d3
noncomputable def c2398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394594035403) c2398trl c2398trr
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394673457718) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d876a5254b5252a480018000), (unpackWindows 7 3 5 0x116c4cb8b62d5c5a032c0030000), c2398t⟩
theorem c2398tll_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tll.values = true := by
  decide +kernel
theorem c2398tlr_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tlr.values = true := by
  decide +kernel
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27261749573) c2398tll c2398tlr (by decide +kernel) c2398tll_closed c2398tlr_closed
theorem c2398trl_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398trl.values = true := by
  decide +kernel
theorem c2398trr_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398trr.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394594035403) c2398trl c2398trr (by decide +kernel) c2398trl_closed c2398trr_closed
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394673457718) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 15002307217
noncomputable def c2399tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3a201d24d9d18807493600000190c080000e9271a000c01d24b80658003a25745a000e8962d4800018000000000600cb480001800000000c8063168003a25
noncomputable def c2399tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1c3a4a5180e88e9294603a3494a519d18d2529468c63494a519d18ca529468c63294a5180074a5294600012949ce8000525273a03a3294a5180075252946
noncomputable def c2399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411758831926) c2399tll c2399tlr
noncomputable def c2399trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3a3494a32dd18d2528cb7463294a32e318ca528cb001d494a32c0030003593001d294a32dd16800048f8c623a4a518065800048f8c5a000123c0e8ca528cb
noncomputable def c2399trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d1880036d38c62000db4dd1880748cb8c6201d232c0e880036d38c623a4a32c00700748cb001c3a4a32c0e88e928cb74623a4a32c0e880748cb
noncomputable def c2399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411844675787) c2399trl c2399trr
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999456774470) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3a0e92a4a529480018000), (unpackWindows 9 3 5 0x463174620744007462d745a032c0030000), c2399t⟩
theorem c2399tll_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tll.values = true := by
  decide +kernel
theorem c2399tlr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tlr.values = true := by
  decide +kernel
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411758831926) c2399tll c2399tlr (by decide +kernel) c2399tll_closed c2399tlr_closed
theorem c2399trl_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399trl.values = true := by
  decide +kernel
theorem c2399trr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399trr.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411844675787) c2399trl c2399trr (by decide +kernel) c2399trl_closed c2399trr_closed
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999456774470) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 15005507217
noncomputable def c2400tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f158def7f0bc56f7bdfc2f1580037f00276f7f2b8013dbdfcae0bc5601bdfc013d807cae0027637f2b82f15800018000000000600cd58000180027601f2b8013d8dfcae0
noncomputable def c2400tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4bf95e6d0026fe579b40048f95e6d4de2f7bf8b6778bdefe2d00263e579b6778806fe2d4de237bf8b67788003e2d019a000f8b53788003e2d4de201bf8b67788defe2d
noncomputable def c2400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2400tll c2400tlr
noncomputable def c2400trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2778800058f000c000da4c000579848304eef7f311800072bcc4e019a000163c09b8dfcc4604ee37f311809b807cc460001caf3098003007cc3604ee01f311809bbdfcc46
noncomputable def c2400trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26e3e563cc09bbf958f3002601f2f8c004f2bcbe304ee000e3cc0098f98ddf0012fe6377d378bdfc5d74de201f175d3788dfc5d700123e6377c009bf98ddf
noncomputable def c2400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16353691) c2400trl c2400trr
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1caf1efe0dfc00f8fe547cabdef1bde01bc0018000), (unpackWindows 9 3 5 0x277026e004e778a6f1019a00240030000), c2400t⟩
theorem c2400tll_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tll.values = true := by
  decide +kernel
theorem c2400tlr_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tlr.values = true := by
  decide +kernel
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2400tll c2400tlr (by decide +kernel) c2400tll_closed c2400tlr_closed
theorem c2400trl_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400trl.values = true := by
  decide +kernel
theorem c2400trr_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400trr.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16353691) c2400trl c2400trr (by decide +kernel) c2400trl_closed c2400trr_closed
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 2) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 15015107217
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0833e03cccc100c3c300304ccd
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 15018307217
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203370cd33340c100c0c30f0c30c1
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0f3c0ff33e3c08cc20cf80f3
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 15021507217
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33cff3e03cfcf30cfbccd0c080c100c3c303334f3e
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 15031107217
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd3ffc000c103304fcf0000c0f0303c3c0f3f0
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f033cc303f0ccfc0f3e0ff34030200cf800f3
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 15037507217
noncomputable def c2405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400c10c334f3f0000c0f0303c3c0fff0
noncomputable def c2405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc303f0ccfc00f300c08033e03cf80cf3
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2405t⟩
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tl.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405tr.values = true := by
  decide +kernel
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 14976715277
noncomputable def c2406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cd0030700c10c33730f0000c0f0300c3c3f00c
noncomputable def c2406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cfc302c00cc0302c0f37c3cdf000b0302
noncomputable def c2406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2406tll c2406tlr
noncomputable def c2406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cfff33003cfcf33fc0cc0f33c3cccff33
noncomputable def c2406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ffc33f3c3fc033fccfcff3f30c0ff033f
noncomputable def c2406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c2406trl c2406trr
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2406t⟩
theorem c2406tll_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tll.values = true := by
  decide +kernel
theorem c2406tlr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tlr.values = true := by
  decide +kernel
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2406tll c2406tlr (by decide +kernel) c2406tll_closed c2406tlr_closed
theorem c2406trl_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406trl.values = true := by
  decide +kernel
theorem c2406trr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406trr.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c2406trl c2406trr (by decide +kernel) c2406trl_closed c2406trr_closed
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 2) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 14976715337
noncomputable def c2407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0ffc0cf000c3c30fcc3cf0
noncomputable def c2407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340c13337cccf030f0cfc33fcc
noncomputable def c2407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2407tll c2407tlr
noncomputable def c2407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3333f37fcd0c080f3
noncomputable def c2407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2407trl c2407trr
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2407t⟩
theorem c2407tll_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tll.values = true := by
  decide +kernel
theorem c2407tlr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tlr.values = true := by
  decide +kernel
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2407tll c2407tlr (by decide +kernel) c2407tll_closed c2407tlr_closed
theorem c2407trl_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407trl.values = true := by
  decide +kernel
theorem c2407trr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407trr.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2407trl c2407trr (by decide +kernel) c2407trl_closed c2407trr_closed
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 14976715477
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x302f00cfc3cdcc33403cdfc00bf03c0030430f0000c0f030cc3c030cd
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc033ffcfcc303ff0cffff33003cc0f333c0cff0333fccc33f3
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 14976715537
noncomputable def c2409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f0ff0ffc3cf000c3c3033c03f0
noncomputable def c2409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343c13337ffcf3f03fc3ff00c1
noncomputable def c2409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2409tll c2409tlr
noncomputable def c2409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3333f37fcd0c080f3
noncomputable def c2409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2409trl c2409trr
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2409t⟩
theorem c2409tll_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tll.values = true := by
  decide +kernel
theorem c2409tlr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tlr.values = true := by
  decide +kernel
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2409tll c2409tlr (by decide +kernel) c2409tll_closed c2409tlr_closed
theorem c2409trl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409trl.values = true := by
  decide +kernel
theorem c2409trr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409trr.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2409trl c2409trr (by decide +kernel) c2409trl_closed c2409trr_closed
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 14976731277
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30233f7cfdc0080c100c3c30f0330c1
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf0200cfc33
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 14976731337
noncomputable def c2411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfd0c080f33033c0c00c3c3000300c1
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2411t⟩
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  decide +kernel
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 14976731477
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30233f7cfdf0080c100c3c30f0f30c1
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc333c0bf02c0cfc33
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 14976731537
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f30f04cfd0c083f3
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 14983139217
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00bc3d33f7cfdf0040c100c3c30c0070c1
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f330fcc33f0cc0f3303bc0ecc08f02fc0b033
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 14986339217
noncomputable def c2415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08cfdf3f700203070c100c3c30f007c3d
noncomputable def c2415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3303cf0f3f0380333c0bf023038c33
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2415t⟩
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  decide +kernel
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 14989539217
noncomputable def c2416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08cfdf3f430203070c100c3c30f007c3d
noncomputable def c2416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf033fc08c0ef038c33
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2416t⟩
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tl.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tr.values = true := by
  decide +kernel
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 14999139217
noncomputable def c2417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403d30f7c3d3007c0100c3c3000040c1
noncomputable def c2417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc33f0cc0f3303bc0e00083020038033
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2417t⟩
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  decide +kernel
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 15002339217
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8cfdf3f40c100c3c30f007c3d
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc3303cc0330038c0ef038c33
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 15005539217
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f7c0100c0c30f0c00c1
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0ef3f430230380f3
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 15011939217
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f0c08c3ef0fbc3d33f7c0100c3c300307cfd
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 15015139217
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f0c08c3ef0fbc3d33f7c0100c3c300307cfd
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 15018339217
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08cfdf3f7c0203070c100c3c30f007c3d
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3303cf0f3f0fb0333c0bf0230f8c33
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 15021539217
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330ffc3e0c08c3ef0cfc3d33f7c0100c3c300307cfd
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 15031139217
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc3f30fbcfd0c0bc3e03f4c3df0f7c0100c3c300304cfd
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 14983147217
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bcfd300bc0203070c100c3c30c004cfd
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf0333c0bf02f038c33
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 14986347217
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f3f70020c0b0c100c3c300304cfd
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc0bc0e00cfc33
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 14989547217
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0bcfd0c0b0c100c3c300304cfd
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc0bc0ec0cfc33
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 14999147217
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08cfdf3f7c02c304c3d00c3c300307c3d
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf0333c0bf02f038c33
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 15002347217
noncomputable def c2429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff0cc0f300ccc0ef038c330c0bcfd00080c100c3c3033f400e
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2429t⟩
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  decide +kernel
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 15005547217
noncomputable def c2430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0e03cccfd00c3c300304302
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  decide +kernel
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 15011947217
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0bc3e03cccfd00c3c300307cfd
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 15015147217
noncomputable def c2432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc30230fbc3e0304cfd00c3c30f007cfd
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2432t⟩
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  decide +kernel
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 15018347217
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302f3f7c020c0b0c100c3c300304cfd
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33fc0bc3ec0cfc33
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 15021547217
noncomputable def c2434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3ef0cc0f333f7cfd00c3c300304302
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2434t⟩
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  decide +kernel
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 15031147217
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc3e03cccfd00c3c300304302
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 14976755217
noncomputable def c2436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0c080f330fccfd00c3c300307cfd
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2436t⟩
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  decide +kernel
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 14976771237
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfd0c080f303303cc00c3c3000300c1
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 14976771257
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd9b6865eb8000048d000039b686400325b36d833d694b613000300736d80000000c804cf5800384c33d604a5b00cf5a5296c0000c96e6cf0000000018033d600006000030079b3c33d60025b00cf5812d84c
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcd9b5f4c067a5b35b7000c39b5f4c0030003793000136d0c08067800058f019e01cd6dc06b252d9e501ac000e79406b012d9e57ae004a52d4067812dcad019e94b72b5eb800094b57ae094a52d40000064302
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783085229) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x96cc039b66d1cda94b4096a529025200240018000), (unpackWindows 4 3 5 0x19e67ac0030000), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783085229) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 14976771297
noncomputable def c2439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7fcc03070c10f333cc00c3c303030fcc
noncomputable def c2439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3ccc3fc0ccc33cc08f02fc0bc33
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2439t⟩
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tl.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439tr.values = true := by
  decide +kernel
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 14976771337
noncomputable def c2440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ccc3033c0c3c33cf0ffc033000c3c30fcc000c
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f330fcf3f3ff4302ff300c133f40f3
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2440t⟩
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tl.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 14976771357
noncomputable def c2441tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303ccfc300cc3333cf0ffc3f3000c3c3003c3c0c
noncomputable def c2441tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f433d3cf7f3d0f04c3dff303010307c3d
noncomputable def c2441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2441tll c2441tlr
noncomputable def c2441trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cc3333ccff3300ccc33fff40020c0bc33
noncomputable def c2441trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3f0fccff3ffccf3f
noncomputable def c2441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2441trl c2441trr
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2441t⟩
theorem c2441tll_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tll.values = true := by
  decide +kernel
theorem c2441tlr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tlr.values = true := by
  decide +kernel
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2441tll c2441tlr (by decide +kernel) c2441tll_closed c2441tlr_closed
theorem c2441trl_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441trl.values = true := by
  decide +kernel
theorem c2441trr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441trr.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2441trl c2441trr (by decide +kernel) c2441trl_closed c2441trr_closed
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 14976771397
noncomputable def c2442tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf030ff0ffc3cf000c3c3033c03f0
noncomputable def c2442tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40c10f30fccff303c1
noncomputable def c2442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2442tll c2442tlr
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3f0fccff303cfffd0c0833333cfc3f
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2442t⟩
theorem c2442tll_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tll.values = true := by
  decide +kernel
theorem c2442tlr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tlr.values = true := by
  decide +kernel
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2442tll c2442tlr (by decide +kernel) c2442tll_closed c2442tlr_closed
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 14976771437
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc3ff3f40c133f43023ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 14976771457
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30203cc0c100c3c300ff0cfd
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 14976771497
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30fccfff0cfcfd0c080f30304ffcfff3c3c00c3c300ff0cfd
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 14976771537
noncomputable def c2446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f30f04cfd0c083f3
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2446t⟩
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tl.values = true := by
  decide +kernel
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446tr.values = true := by
  decide +kernel
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 14976771557
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f33ff43020fcc3c1fff00c1f3f0030f0c3c3c0ff0cfd
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 14976771597
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc30203ccc3f03043fcfff3c3c00c3c30f3f0cfd
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 14976779337
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f330fcf3f3ff43020f04cfd0ff40f3
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 14976779357
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c3df333fcc0307ff0f033f3000c3c30f3c3f0c
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3f330fcf3f3ff430203f4cfd0ff40f3
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 14976779397
noncomputable def c2451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f333fcc0307ff000c3c30f3c3c0c
noncomputable def c2451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc0f30ff4ffd0c083f3
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2451t⟩
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  decide +kernel
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 14976779437
noncomputable def c2452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03043c133f7cfc00c3c30f0f3ffc
noncomputable def c2452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f33ff7ffd0c083f3
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2452t⟩
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  decide +kernel
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 14976779457
noncomputable def c2453tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d620001234cface6d8ec0000000c804cfa812d8ec00000000600cf5800018033ea000e3b0cfaa66d8ec
noncomputable def c2453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc96ef2f5f58ce739b5000c01ef2f5f5881339b50000dde6c640678003dad7d6200266d5f58a6739b5
noncomputable def c2453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16227097) c2453tll c2453tlr
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19f36eeb9c067807bae7019e96eeb9c0030f797db019e000163c0030003793000cdde5f6c0000064302019e99b7754067ce6ddd533eb39cdb14cfa80096c533ea04cdb14cfaa6736c5019e04b77540006f36302
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886815933) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26dda5bb00f6dde47bcce734ce604ce736a66d025a00240018000), (unpackWindows 4 3 5 0x33ea033c0030000), c2453t⟩
theorem c2453tll_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tll.values = true := by
  decide +kernel
theorem c2453tlr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tlr.values = true := by
  decide +kernel
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16227097) c2453tll c2453tlr (by decide +kernel) c2453tll_closed c2453tlr_closed
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886815933) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 14976779497
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43c133f7cfdf3f3ffc00c3c30f0f00c1
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0fccc3f0c0bc3303cfc3f
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 14976779537
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fccc3f33fc3020f04cfd0ff40f3
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 14976779557
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0f33ff43020fcccfd03043c1f3f0030f0c3c3cfff03fd
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 14976779597
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff03cc3fd0c083f30f07ffc0307c3c00c3c30f3f0cfd
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 14986387217
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0800e0c0b3023c08cfdf3f40c100c3c30c304002
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f330fcc33f0cc0f33f3bfcec3383cecf38033
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 14995987217
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0cf30c0fc0fce00c0803ce003cc30fd003040cc13cfc000303c0c00f303ffc03ffd
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 15015187217
noncomputable def c2460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3fe03cccfd00c3c300304302
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  decide +kernel
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 15018387217
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0bc3e0c0b3023c08cfdf3f40c100c3c30c307c02
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f330fcc33f0cc0f33ffbffef3f83fecffb033
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 14976795237
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff30fc3ff03cf3023c0b0f333f40c1c30700c00c3c303330302
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 14976795337
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcccf330f0cf03030cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fcf3f33fc30203cccfdff300c13ff43f3
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 14976795537
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fccff0ffc0f30f04cfd0c083f3
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 16259867217
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf02c0c0bc302f000b03c13c03403020c30400c1c030400f0000c0c0303c00403c1
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0fc30ff00fcc00f3c03cf03f33c0cf00330c0cc030ef3c08300ec0c3bf033
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 16259947217
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0200c080f023c0f403c1f0f07f0020c304f0010030400f0000c0c030c03c330c1
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff30fff0fcc00f300fcc303f3c0cfc033cc0cc030e0c03b300ef0c3bf033
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 2) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 16263043217
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302300bc020c080c100c3001f0070c1
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0cc0f3c3cf033fc08c0ef038c33
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 16266243217
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc0b0c100c3c010307002
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc33303bc0e00cfc33
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 16269443217
noncomputable def c2469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f3c3ccc33f03b033f0cff02cc08f02c304030f0040c10c08c0e
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2469t⟩
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  decide +kernel
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 16275843237
noncomputable def c2470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e03cc0c100c000cf004302
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2470t⟩
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  decide +kernel
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 16275843257
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3002300b0c1f0040c1000bc0c000700c00c000c3033001
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f330ffc33c0ccc3303ccc0ef038f020c0b302fc08033
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 16275843277
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c080c1c3040023033c0c00c000cc033c01
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3303cf0f3f0380333c0bf023038c33
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 16275843297
noncomputable def c2473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080c1c3043023033c0c00c000cc033c01
noncomputable def c2473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3303cf0f300cf033fc08c0ef038c33
noncomputable def c2473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2473tl c2473tr
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2473t⟩
theorem c2473tl_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tl.values = true := by
  decide +kernel
theorem c2473tr_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473tr.values = true := by
  decide +kernel
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2473tl c2473tr (by decide +kernel) c2473tl_closed c2473tr_closed
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 16275843337
noncomputable def c2474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e03cc0c100c000cf004302
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2474t⟩
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  decide +kernel
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 16275843357
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc303f3c0cc00330c0cff03300c0800c1000080001000c0000c3c004300e
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 16275843377
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffc3303cc033303bc0e30cc3020304002f0300300030c0cf00400e
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 16275843397
noncomputable def c2477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xef0040c10c0bc0c00c000c3030c01
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc33f03803330cc0f3
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2477t⟩
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tl.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 16275843457
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e30380f3f0040c100c003c3004302
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 16275843477
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c080c1c304c0230f3c3c00c003cc0f3c01
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc3303cf0f3f03b0333c0bf023038c33
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 16275843497
noncomputable def c2480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330fcc33303bc0ef0cfc010304c3c00c003cf0f0302
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2480t⟩
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  decide +kernel
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 16275843557
noncomputable def c2481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e03cc0c100c003cf004302
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2481t⟩
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  decide +kernel
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 16275843577
noncomputable def c2482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f0038c0e03cc0c10c08c0100c003cf0040c2
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2482t⟩
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  decide +kernel
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 16275843597
noncomputable def c2483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e03cc0c100c003cf004302
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  decide +kernel
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 16279051217
noncomputable def c2484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e03cc00d00c3c010304302
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  decide +kernel
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 16279091217
noncomputable def c2485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e03cc00d00c3c010304302
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  decide +kernel
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 16282243217
noncomputable def c2486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330fcc33f038033f0cc30200380c100c3c010008c0e
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  decide +kernel
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 16285443217
noncomputable def c2487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff0cc03330cc0f33038302003bc0100c0c010307c0e
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2487t⟩
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  decide +kernel
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 16291867217
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc337c0100c0c30f0c00c1
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3cf03ecc08f0200f8c3e
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 16291947217
noncomputable def c2489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc30230fbc3e0304cfd00c3c30f007cfd
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2489t⟩
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  decide +kernel
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 16295043217
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f80f30304030f004302
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 16298243217
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc0b0c100c3c010307c02
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f3c3ccc3330fbc3ec0cfc33
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 16301443217
noncomputable def c2492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0fbc3303cc30200c3c010304c3e
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2492t⟩
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  decide +kernel
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 16307843237
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c08c3e03cfc0100c000c03300c1
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 16307843337
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3e0c08c3e03cff0103040cc00c0330f007cc1
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 16307843377
noncomputable def c2495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03cc0c100c00ccf004302
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2495t⟩
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 1) c2495t.values = true := by
  decide +kernel
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 16307843477
noncomputable def c2496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03cc0c100c00fcf004302
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2496t⟩
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 1) c2496t.values = true := by
  decide +kernel
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 16307843497
noncomputable def c2497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03cc0c100c00fcf004302
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2497t⟩
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 1) c2497t.values = true := by
  decide +kernel
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 16311091217
noncomputable def c2498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3e0c08c3e03cc0c1f307c0100c0330fc040cd
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2498t⟩
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  decide +kernel
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 16314251217
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc303f00cfc00fe0c0f8033e003cc0cc20c0340302003040030300c0f0010c30403c2
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 2) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 16317451217
noncomputable def c2500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff04300d3cf04f0c10cf043fc100304cff03c004c0f0000c0c03030fc030c1
noncomputable def c2500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff0ccfc0cf30c0fc3f3f0fcf8333e03cf8303e0fc34030200cf800f3
noncomputable def c2500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c2500tl c2500tr
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2500t⟩
theorem c2500tl_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tl.values = true := by
  decide +kernel
theorem c2500tr_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500tr.values = true := by
  decide +kernel
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 2) c2500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c2500tl c2500tr (by decide +kernel) c2500tl_closed c2500tr_closed
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 17536643217
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ccc3ff0cf03330cc0f33c08302cc0b0c100c00c1f00bf02
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 21376643237
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080f3033003000300c1
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 21376651257
noncomputable def c2503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080f30304030033000d
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2503t⟩
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 1) c2503t.values = true := by
  decide +kernel
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 21376667257
noncomputable def c2504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fc03330cfc33003400200c00cc0304302
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2504t⟩
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 1) c2504t.values = true := by
  decide +kernel
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 21376675257
noncomputable def c2505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc33f0cc0f3003430200c00cc0304033
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2505t⟩
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  decide +kernel
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 21376691257
noncomputable def c2506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c080f30304030033000d
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2506t⟩
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  decide +kernel
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c2705M : Machine 4 := unpackMachine4 15232715437
noncomputable def c2705tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c2705tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfcf0f0f3cfcf3cfc
noncomputable def c2705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c2705tll c2705tlr
noncomputable def c2705trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf083020308fcd3337ccd0f37fcd
noncomputable def c2705trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3f03fc33f03cc3f300fcf3f
noncomputable def c2705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2705trl c2705trr
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705tll_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tll.values = true := by
  decide +kernel
theorem c2705tlr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tlr.values = true := by
  decide +kernel
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c2705tll c2705tlr (by decide +kernel) c2705tll_closed c2705tlr_closed
theorem c2705trl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705trl.values = true := by
  decide +kernel
theorem c2705trr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705trr.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2705trl c2705trr (by decide +kernel) c2705trl_closed c2705trr_closed
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 15232771437
noncomputable def c2706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c203cfcfd0304cfd0c08ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2706t⟩
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  decide +kernel
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 15232779437
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f30fcc0fffff4302f3f43fd3ff43c2
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 15232795437
noncomputable def c2708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc0f30c083c203fccfdf3f00c1f0f0030f0c0c3c33f3cfd
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  decide +kernel
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 15251843457
noncomputable def c2709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0f0800e303bc010304c3c00c003c3004302
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2709t⟩
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  decide +kernel
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 15271043457
noncomputable def c2710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e03cc0c100c0c3cf004302
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2710t⟩
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  decide +kernel
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 15290243457
noncomputable def c2711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f80f3030430200c0c3cf0043c2
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2711t⟩
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  decide +kernel
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 15293443457
noncomputable def c2712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e03cc0c100c0c3cf004302
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2712t⟩
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  decide +kernel
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 15232651477
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33023c0bc02c334c020c080c1c30403c00c0c3030f00cd
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03cf0f3c0fcfc2ff083c2330bcc2cf0b033
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 15232659477
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0b3023c0bc02000b0020c080cdc30400d000403030c0c3c03070cd
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffc3cf03303cc03fff0b3c23f0bcc2c308cc20f08033
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 15232675477
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc0b0c10334c3c00c0c3003070cd
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc3cc03fc0fffc2c0cf3c2f3083c23f080f3
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 15232691477
noncomputable def c2716tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x174680039f8ed1a000e7e31b5807ebe00637ebb97700007aeebe00031ebbbbb018e8e7ebd0c6d739faf4018d800058c0000000060178d8000180c6d639faf4018ece7ebd0
noncomputable def c2716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc76801cfcd76ba0e73f3506363f5dcb418dcfd772ddae801cfcd7b46ce739f80000000c807b468e739f8ed1a01ce7e17468e739f85d1b39ce7e00005dd7201
noncomputable def c2716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599473138168) c2716tll c2716tlr
noncomputable def c2716trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18e8fd7a3ac6d73f5e8e80003af1c1ac6d600270680000071c1ac6d63f5e8eb1b5800030200000190c0b6bc0003f6ddae939cfcd71da4e73f3500313f5ddd40003ae4302
noncomputable def c2716trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdae939f9b7f1da4e7e6dfc76801f9b7f6ba0e7e6dfc76839f9b7c00c0003dc70031775f71c0035dd7893dacc000120c0030003893daf0000369f6ba007e6df
noncomputable def c2716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107055249978) c2716trl c2716trr
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3425788444469) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cfc39f803f4fd71faf775e7398e7300e7ebb80018000), (unpackWindows 8 3 5 0x63a0c6f6bc0018c769b5d31b58000), c2716t⟩
theorem c2716tll_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tll.values = true := by
  decide +kernel
theorem c2716tlr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlr.values = true := by
  decide +kernel
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599473138168) c2716tll c2716tlr (by decide +kernel) c2716tll_closed c2716tlr_closed
theorem c2716trl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trl.values = true := by
  decide +kernel
theorem c2716trr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trr.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107055249978) c2716trl c2716trr (by decide +kernel) c2716trl_closed c2716trr_closed
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3425788444469) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 15232707477
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc0b0c10334c3c00c0c3003070cd
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cf03f3f0bfc2f3083c2cf0b033
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 15232731477
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc0b0c103f4c3c00c0c3003070fd
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cf03f3f0bfc2f3083c2cf0b033
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 15232755477
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc08f02f008cfdf3f430203f40c1c307c3000c0c3030f30fd
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30ff0f3c0ffc3fc0ccfc2ff083c2330bcc2cf080f3
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 15232787477
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc0b0c103f4c3c00c0c3003070fd
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cf03f3f0bfc2f3083c2cf0b033
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 15235843497
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08302cc08f0230f00c100c003cc0f30c1
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ff3338c333f080cec33bc33
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 15251843497
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33803ce03304030200f080f3c0fcf0303c000c00f3000cf000c1
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff3cfcc3ff33ffcc0cf30f3cc00f30ff38f0330c3cc33f3
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 15267843497
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fccfef3fbc33030430200c0c3cf0f03c2
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 15283843497
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc3333fbcfe03cc302fff00c10ff003030f3c3c3ff03c2
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 15232643537
noncomputable def c2725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0f083c10c080f33ff0cfc0ff0c3c00c03f003f00c1
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2725t⟩
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  decide +kernel
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 15251843577
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c203380f33cf00c100c033030f0302
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 15258243577
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce03cc30200c0c3c03043c2
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 15267843577
noncomputable def c2728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc30200c0c3c03043c2
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2728t⟩
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  decide +kernel
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 15283843577
noncomputable def c2729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0ff83c203f80f30f04ffc0304c3c00c03f033f0302
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2729t⟩
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  decide +kernel
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 15287043577
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc0fe0ff83f30c080c10f04cfc00c0c3c3ff03c2
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 15290243577
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc30200c0c3c03043c2
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 15293443577
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f303f83fe0fcc0c10c08cfc00c0c3c3ff03c2
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 15232643597
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f080f3030403030f0302
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 16519051217
noncomputable def c2734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20c380f33304c0d00c30300304302
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2734t⟩
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  decide +kernel
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 16522251217
noncomputable def c2735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0f300fc30e0f0800e00cc30230340020304030c0c0c0133040c2
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2735t⟩
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  decide +kernel
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 16525451217
noncomputable def c2736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20c380f33304c0d00c30300304302
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2736t⟩
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  decide +kernel
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 16531851217
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c10f304cff0333c0c3f000304c33033cc00c30000c0c030330c0c0f0
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc00f300c380f0e033cc3f0d00c083c0d0ff04300d0cc3403c2
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 16535051217
noncomputable def c2738tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x4ccf030fc0cff030cc0cf30000c0c030330c0c0f0
noncomputable def c2738tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc10c3043cc10cf043f01030043c010cc0400c1
noncomputable def c2738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c2738tll c2738tlr
noncomputable def c2738trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0e0030803c20003800020f034330d0fc340302
noncomputable def c2738trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff000fc0c3f003fc00f303c380033030cc0cf3
noncomputable def c2738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c2738trl c2738trr
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2738t⟩
theorem c2738tll_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738tll.values = true := by
  decide +kernel
theorem c2738tlr_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738tlr.values = true := by
  decide +kernel
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c2738tll c2738tlr (by decide +kernel) c2738tll_closed c2738tlr_closed
theorem c2738trl_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738trl.values = true := by
  decide +kernel
theorem c2738trr_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738trr.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c2738trl c2738trr (by decide +kernel) c2738trl_closed c2738trr_closed
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 16538251217
noncomputable def c2739t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ff00ccc03c200c3800f300c08300d0300800c1000c0c0300c3040cc2
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2739t⟩
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739t.values = true := by
  decide +kernel
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 16541451217
noncomputable def c2740tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0303c0ccf030fc0c330000c0c030330c0cf30
noncomputable def c2740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff043cc10cf0400c10f00433010fc0430c1
noncomputable def c2740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c2740tll c2740tlr
noncomputable def c2740trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30e00f08000e0303803020f034330d0fc3400c2
noncomputable def c2740trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0c3f003fc0cf3000cc0c33003cc003f
noncomputable def c2740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c2740trl c2740trr
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2740t⟩
theorem c2740tll_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tll.values = true := by
  decide +kernel
theorem c2740tlr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tlr.values = true := by
  decide +kernel
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c2740tll c2740tlr (by decide +kernel) c2740tll_closed c2740tlr_closed
theorem c2740trl_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740trl.values = true := by
  decide +kernel
theorem c2740trr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740trr.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c2740trl c2740trr (by decide +kernel) c2740trl_closed c2740trr_closed
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 16551051217
noncomputable def c2741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20cf80f33304c0d00c30300304302
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2741t⟩
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  decide +kernel
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 16554251217
noncomputable def c2742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc23008302cc0b0c13304c0100c30300304c0d
noncomputable def c2742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03cf0f3c0fc33eccf803ecf08fc2c0fb033
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2742t⟩
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  decide +kernel
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 16557451217
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbc0d0c083c23307cc100c30300304c0d
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf303fccfffff80f3fcf83fe3ff8cf3
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 16567051217
noncomputable def c2744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c10ff0400c10c3040cc1333c0c3f0000c0c030303c0cff0
noncomputable def c2744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc00f3033cc00ff00f08033e0cc343f0d00c080f3e
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2744t⟩
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 2) c2744tl.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 2) c2744tr.values = true := by
  decide +kernel
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 2) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 16570251217
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc00ff00f08033e003cc300d00c0800c1000c0c0300c3040cc2
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 16573451217
noncomputable def c2746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0400c10c30433c1333c0c3f0000c0c030303c0cff0
noncomputable def c2746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc00f3033cc00ff00f08033e0cc343f0d00c080f3e
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2746t⟩
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tl.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tr.values = true := by
  decide +kernel
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 16531859217
noncomputable def c2747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f01000700100c303030c0c01
noncomputable def c2747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08002c008c023c340cd0034c0d0c370cd
noncomputable def c2747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2747tll c2747tlr
noncomputable def c2747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e00cc00ec03830e0f0b3c2030b0c23308fc2
noncomputable def c2747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc33fccfc0ffc3cc03f0ccf33303cf03f
noncomputable def c2747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2747trl c2747trr
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2747t⟩
theorem c2747tll_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tll.values = true := by
  decide +kernel
theorem c2747tlr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tlr.values = true := by
  decide +kernel
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2747tll c2747tlr (by decide +kernel) c2747tll_closed c2747tlr_closed
theorem c2747trl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747trl.values = true := by
  decide +kernel
theorem c2747trr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747trr.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2747trl c2747trr (by decide +kernel) c2747trl_closed c2747trr_closed
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 16563859217
noncomputable def c2748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c133043c103073013c070c13004001c0070f000c00f033c0301
noncomputable def c2748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xb002cf34ccd0f34fcd033730d3c34c0d003700d0c370cd
noncomputable def c2748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2748tll c2748tlr
noncomputable def c2748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf8033c0f8fc200f833e0f0b0c23308f020c0b302030b3c2
noncomputable def c2748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00fc3f3cfcc0f30ccf333c3cf03f
noncomputable def c2748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2748trl c2748trr
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2748t⟩
theorem c2748tll_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tll.values = true := by
  decide +kernel
theorem c2748tlr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tlr.values = true := by
  decide +kernel
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2748tll c2748tlr (by decide +kernel) c2748tll_closed c2748tlr_closed
theorem c2748trl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748trl.values = true := by
  decide +kernel
theorem c2748trr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748trr.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2748trl c2748trr (by decide +kernel) c2748trl_closed c2748trr_closed
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 16515867217
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c308302cc08f02c304c0d00c0c010307002
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f300fc0ffc038033cf08fc200380f3
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 16531867217
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08302cc0b0cd3c340cdc008cc103070c13004030c0c0c303c04c0d
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc33f03ff0f30ccc0f300ff30ec03830e3f0b0c20f0b3c20038033
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 16547867217
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02c3370020c0b0c13034c0100c0c3003040cd
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03cf0f300fc03ec0fb3c2c3083c23f08033
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 16563867217
noncomputable def c2752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f023f370020c08ccd0f34c0dcf04fc13c373cd
noncomputable def c2752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2752tll c2752tlr
noncomputable def c2752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffb3feccf80fec3f803ec0fb3c2c3083c23f0833e
noncomputable def c2752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc33f03ff0ff0fcf3f30ccc0f3c3cc03f
noncomputable def c2752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2752trl c2752trr
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2752t⟩
theorem c2752tll_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tll.values = true := by
  decide +kernel
theorem c2752tlr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tlr.values = true := by
  decide +kernel
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2752tll c2752tlr (by decide +kernel) c2752tll_closed c2752tlr_closed
theorem c2752trl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trl.values = true := by
  decide +kernel
theorem c2752trr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trr.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2752trl c2752trr (by decide +kernel) c2752trl_closed c2752trr_closed
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 16531875217
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330b3023c0b0cd3c340cd0c08cc103070c13004030c0c0c303c04c0d
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff33f03ff03fc3cc03f0cff333cc3b033c03b3c23f0800e0c380f3
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 16563875217
noncomputable def c2754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc133c0c0100c00f0c3c0f01
noncomputable def c2754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302cf34fcd0c08ccd3f04c0d3c343cd
noncomputable def c2754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2754tll c2754tlr
noncomputable def c2754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc33eccfb0333f0803e33083c2cf0b03e
noncomputable def c2754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03fc3cc3f3cfcf33f
noncomputable def c2754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2754trl c2754trr
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2754t⟩
theorem c2754tll_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tll.values = true := by
  decide +kernel
theorem c2754tlr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tlr.values = true := by
  decide +kernel
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2754tll c2754tlr (by decide +kernel) c2754tll_closed c2754tlr_closed
theorem c2754trl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754trl.values = true := by
  decide +kernel
theorem c2754trr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754trr.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2754trl c2754trr (by decide +kernel) c2754trl_closed c2754trr_closed
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 16512691237
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc0d00c000c0304302
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 16512691337
noncomputable def c2756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc0d00c000c0304302
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2756t⟩
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  decide +kernel
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 16512691437
noncomputable def c2757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc3023c340cd0f0803c030433000c0c303cc0c0d
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2757t⟩
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  decide +kernel
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 16512691537
noncomputable def c2758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc3c23f3430203ccf0d0f04c0d0cf003003c003c0304ccd
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2758t⟩
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  decide +kernel
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 16512691557
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc0d00c003c0304302
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 16512691597
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc0d00c003c0304302
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 16512731337
noncomputable def c2761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff33f43020f0bc0c030400c00c3c303030c3d
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2761t⟩
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  decide +kernel
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 16512731357
noncomputable def c2762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3020f080f30304c3d00c3c30f030cfd
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2762t⟩
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  decide +kernel
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 16512731437
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303ffcfd0c083c20304c3d00c3c30f0f0cfd
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 16512731537
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc30230f4cfd3ff43c2
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 16512731557
noncomputable def c2765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3020f080f30304c3d00c3c30f0f0cfd
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2765t⟩
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  decide +kernel
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 16512731597
noncomputable def c2766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03cc3020f080ff33f4c3df0f7c3c00c3c300307cfd
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  decide +kernel
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 16515947217
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc2cc08f02fc08c3df0080c100c0c01c304302
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cf03f003b00ecf08fc2ff0b033
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 16547947217
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0b3023c0bc0233f7cfd0c080fdc304c3d300403030c3c3003070fd
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff03cfc3ec0cf0f3c0fbfc200fb3c2f3083c23f08c3e
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 16512771237
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c083c203cc0c100c000c0330c3d
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 16512771257
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03043c100f40cc00c00f00fc03cc
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc30233f43fd3ff43c2
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 16512771337
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3020f080f30304c3d00c03300330f3d
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 16512771377
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00cc0304302
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 16512771437
noncomputable def c2773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c2773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203cfcfd0304c3d33f4302
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2773t⟩
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tl.values = true := by
  decide +kernel
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tr.values = true := by
  decide +kernel
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 16512771457
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00fc0304302
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 16512771537
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0f08ffd0c080f330f40c10f040fc00c03f00ff0cfd
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 16512771557
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3020f083f333f43c130f43fc00c00fc0304ffd
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 16512771577
noncomputable def c2777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00fc0304302
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2777t⟩
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  decide +kernel
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 16512771597
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f30c083c20fccc3d33f43fc00c00fc0304ffd
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 16512779217
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3020f083f30ff40fd33f43c100c00c130f4ffd
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 16512795217
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f080f330f40300304302
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 17795843257
noncomputable def c2781tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c130f0730c1c030430c100f04c00cc000400f0000c0c030c03c000c1
noncomputable def c2781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c2cc30b3f0233c083f0230308c30203c0803020c00b3002c0c0b0f02
noncomputable def c2781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c2781tll c2781tlr
noncomputable def c2781trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cecc33b030e0c038030e30c38cfc20ff080fc2c0f08c3c2c3f0b3fc2
noncomputable def c2781trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303ff30fff00ff300fc00ff00fff03f330fcf00f3300cc00f300fcf003f
noncomputable def c2781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c2781trl c2781trr
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2781t⟩
theorem c2781tll_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tll.values = true := by
  decide +kernel
theorem c2781tlr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tlr.values = true := by
  decide +kernel
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c2781tll c2781tlr (by decide +kernel) c2781tll_closed c2781tlr_closed
theorem c2781trl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trl.values = true := by
  decide +kernel
theorem c2781trr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trr.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c2781trl c2781trr (by decide +kernel) c2781trl_closed c2781trr_closed
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 17795843457
noncomputable def c2782tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc307300100304c0c1003c300f0000c30030300c0c03c
noncomputable def c2782tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c203c083f02cfc08330200f04c3c100c0b3302
noncomputable def c2782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c2782tll c2782tlr
noncomputable def c2782trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e0c03b300e00c3b3fc2ccf080fc20ff08c00e
noncomputable def c2782trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ff003fcc0ff00ffc03f3cc33800f3303ccc3f3
noncomputable def c2782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2782trl c2782trr
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2782t⟩
theorem c2782tll_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tll.values = true := by
  decide +kernel
theorem c2782tlr_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tlr.values = true := by
  decide +kernel
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c2782tll c2782tlr (by decide +kernel) c2782tll_closed c2782tlr_closed
theorem c2782trl_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782trl.values = true := by
  decide +kernel
theorem c2782trr_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782trr.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2782trl c2782trr (by decide +kernel) c2782trl_closed c2782trr_closed
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 17799043217
noncomputable def c2783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc20c0b3023c0b0c100c30010304c02
noncomputable def c2783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3cf03f03ff033cf08fc230380f3
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2783t⟩
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  decide +kernel
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 17811843237
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c000c03043c2
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 17811843337
noncomputable def c2785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c000c03043c2
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2785t⟩
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  decide +kernel
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 17811843357
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc20c00b300200c0800c1000c0000c000040002
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003cc003f300fc0033cc30803c20c038c033
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 17811843377
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30b30230083023c0b0c1000b00c00c000c0307002
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc3cc03fc0fc033c0ccfc20f0b3c230380f3
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 17811843397
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3080302003083002000c0000c003073002
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f300fcc03300f08300e000cc00f3
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 17811843457
noncomputable def c2789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e30380f3030430200c003c30043c2
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2789t⟩
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  decide +kernel
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 17811843497
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fcc333c380ce3ccc3020f0803c00c03300304c0e
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 17811843537
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fcfce3c38cce03cc3c20f043020cf003003c003c0304c0e
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 17811843557
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c003c03043c2
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 17811843577
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c308302cc08f0203070c100c003cc0f0c02
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff0f300ff03f303b0330f0b3c23f080f3
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 17811843597
noncomputable def c2794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c003c03043c2
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2794t⟩
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  decide +kernel
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 17815091217
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c00c100343c2
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 17815171217
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fcfce3c38cce03cc3c20cf43020f0403003c00c100f4c0e
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 17827859217
noncomputable def c2797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c080c20c0b002300b30233370c1c03400100c3c300304002
noncomputable def c2797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f03cf0f3c0fcc3e00cf3c233083c23f0b033
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2797t⟩
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tl.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tr.values = true := by
  decide +kernel
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 17827867217
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cd333430203070c100c0c30f0c00cd
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ff00fb03e0f0b3c23f08c3e
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 17827875217
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308302cc08f02c304ccd00c3c300304c02
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3cf03f03ff033cf08fc230f80f3
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 17827899217
noncomputable def c2800tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c3e3c71b4370f8f1c6d05dbfc6e1b4370ff1b86d005bfc6e1b4376ff1b86d0ddbf86e1b4016fe1b86d05dbf86e1b4170fe1b86d000000000602db48000180dc3f86e1b4170ff1b86d0
noncomputable def c2800tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1705f1b8a41dc17c6e290576de1b8a41dc1786e290416de1b8a41ddb786e290576d8003c25ddb6000f09400000032015dbe3c71b4376f8f1c6d005b6000f095705e1b8a41
noncomputable def c2800tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98665875152) c2800tlll c2800tllr
noncomputable def c2800tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16df1b8a595db7c6e2965705f1b8a59ddb786e296400071b8a59dc17c6e2967705e1b8a5905b786e296400061b8a595db7c6e290776df1b8a415c1786e296576de1b8a59
noncomputable def c2800tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb370dc7d82ecdc371f60b8370dc7d82ec01e39b6dbb0078e6db6e0dc371f576d8f1ca59ddb63c729677058f1ca5900003c729657058f1ca5905b63c7296400b0078e6d
noncomputable def c2800tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3809084148313) c2800tlrl c2800tlrr
noncomputable def c2800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98232404545) c2800tll c2800tlr
noncomputable def c2800trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdc3ec68000638fb1addb6000123816d800048e5db60001238000006fb1a0000dc50c0adbb638dc7d00000190c0800b638dc7d82e18e371f6db8638dc7d82ed8e371f40006394302
noncomputable def c2800trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1705e38d862dc178e3618b705b70d862ddb601ced09705b70d86205b6dc3618b7058073b4205b601ced0adb86394faeb6e0dc53eba0b86394fae5c1601ced0976d8073b42
noncomputable def c2800trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248473137070) c2800trll c2800trlr
noncomputable def c2800trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2db861b85b782e1c6e16dc0030003793dc1601e21c816d807887282e186e16de0bb6394feeb6ed8e53fbadbb3714fee002cdc53fba0bb3714fee002d8e53fb97058078872
noncomputable def c2800trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20b800039e3b6e0000e78c00371b87d3b6ec000f73c00361b87d3000c3c71f4c00b71b8dbf002c3c736fc00b0003dbf82e03c716dedb80f1c5b7002d86e36fe0bb0003dcf
noncomputable def c2800trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3141887821239) c2800trrl c2800trrr
noncomputable def c2800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98217547874) c2800trl c2800trr
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3142631611517) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1e39c6e30dc0078c71adc340018000), (unpackWindows 11 3 5 0x1bb6d76d82dbb6ed05d800b5b7082e1b82d7058000), c2800t⟩
theorem c2800tlll_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tlll.values = true := by
  decide +kernel
theorem c2800tllr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tllr.values = true := by
  decide +kernel
theorem c2800tll_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98665875152) c2800tlll c2800tllr (by decide +kernel) c2800tlll_closed c2800tllr_closed
theorem c2800tlrl_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tlrl.values = true := by
  decide +kernel
theorem c2800tlrr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tlrr.values = true := by
  decide +kernel
theorem c2800tlr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3809084148313) c2800tlrl c2800tlrr (by decide +kernel) c2800tlrl_closed c2800tlrr_closed
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98232404545) c2800tll c2800tlr (by decide +kernel) c2800tll_closed c2800tlr_closed
theorem c2800trll_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trll.values = true := by
  decide +kernel
theorem c2800trlr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trlr.values = true := by
  decide +kernel
theorem c2800trl_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248473137070) c2800trll c2800trlr (by decide +kernel) c2800trll_closed c2800trlr_closed
theorem c2800trrl_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trrl.values = true := by
  decide +kernel
theorem c2800trrr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trrr.values = true := by
  decide +kernel
theorem c2800trr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3141887821239) c2800trrl c2800trrr (by decide +kernel) c2800trrl_closed c2800trrr_closed
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98217547874) c2800trl c2800trr (by decide +kernel) c2800trl_closed c2800trr_closed
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3142631611517) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 17827915217
noncomputable def c2801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc20f08302cc08f02c304ccd00c3c300304c02
noncomputable def c2801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc33fccfc0ff03cf0f33f08c3ec0cf03f
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2801t⟩
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  decide +kernel
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 17827939217
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fcc3e0c083c2f0fbc3d33f7c0100c3c300307cfd
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 17827947217
noncomputable def c2803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc3c230fbc3e33f7cfd00c3c300304302
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2803t⟩
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  decide +kernel
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 17827955217
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02330b302f0083023c08cfdf3f40c100c3c30c304c02
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc3cf03ff0fcc3ec0ccfc20f0b3c2ff080f3
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 17831043217
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c3c0103043c2
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 17843843237
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e03cc0c100c000c0330302
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 17843843277
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203043c10c080cc00c00f00fc03cc
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc3fe30f80fe33f8ffe
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 17843843337
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80f3030430200c033003303c2
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 17843843357
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c20300803020c30800c1000c000cc00c073002
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03f00cfc033300f08303e300cc00f3
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 17843843377
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c00cc03043c2
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 17843843397
noncomputable def c2811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc03f00cfc03330c0f8c033003cc0cc20c30b30c2cc00800300033000c100c0803c2
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2811t⟩
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811t.values = true := by
  decide +kernel
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 17843843537
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff3ff8c3e33f80f30c080c10f040fc00c03f00ff03c2
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 17843843557
noncomputable def c2813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cccfe3ff83f30f083c10c083fc00c00fc0304c3e
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2813t⟩
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  decide +kernel
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 17843843577
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c00fc03043c2
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 17843843597
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f333f8ffe0fcc3020f083fc00c00fc0304c3e
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 17847091217
noncomputable def c2816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80f3033430200c033003043c2
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2816t⟩
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  decide +kernel
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 17847171217
noncomputable def c2817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff3ff8c3e33f80f30c080fd0ff40c100c03f00f043c2
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2817t⟩
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  decide +kernel
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 19075843257
noncomputable def c2818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3083c23c08302cc080c200080c1c30700c00c000c0007002
noncomputable def c2818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f03cf0f330fc03330cf0ce3f080ce333bc33
noncomputable def c2818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2818tl c2818tr
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2818t⟩
theorem c2818tl_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tl.values = true := by
  decide +kernel
theorem c2818tr_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tr.values = true := by
  decide +kernel
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2818tl c2818tr (by decide +kernel) c2818tl_closed c2818tr_closed
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 19075843457
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b3023c083c203070c100c303c3004302
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3ccc3f03ffc33003b00e33380f3
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 19079051217
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b3023c0b00d00c00c1c304302
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc0f33f08ccef0cf0f3
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 19079091217
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b30d03370cd3cc00c100c0c300cc300d
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ccc3f3cfff333338fcef0cc0f3
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 19091843237
noncomputable def c2822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0303f0cfc000cccc00f000c30300cc30f0
noncomputable def c2822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08fc1ff043023307cc13c33f0c03043c1
noncomputable def c2822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2822tll c2822tlr
noncomputable def c2822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcfc33fccc0f3f338fce3c3bf0e333bfce
noncomputable def c2822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c2822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2822trl c2822trr
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2822t⟩
theorem c2822tll_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tll.values = true := by
  decide +kernel
theorem c2822tlr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tlr.values = true := by
  decide +kernel
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2822tll c2822tlr (by decide +kernel) c2822tll_closed c2822tlr_closed
theorem c2822trl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822trl.values = true := by
  decide +kernel
theorem c2822trr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822trr.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2822trl c2822trr (by decide +kernel) c2822trl_closed c2822trr_closed
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 19091843257
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3303ccc3f0c083c200c030c0304cce
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 19091843277
noncomputable def c2824tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25a927916690000000c804009279166996a49bf35929aa013cd6400249bf35929a926fcd64a6a404f3590009013cd6496a404f359352d013c8d00000000060012d013c8d0d53404f23425aa013cd64
noncomputable def c2824tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x352d722f94a0001c8be52812d722f94ad4b5c8b2528000722c94a04b5c8b252b54d722c94a04b204df8b812c8009e2ed4b200278b8000006430296a89e459a69aa2791669000001be46b52c8137e2e
noncomputable def c2824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2862905628265) c2824tll c2824tlr
noncomputable def c2824trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12c800058fd532000120e99c8000483d4b404de9cb54d0009a7204b404de9ca595800048304b400269ca9aa0009e66d532002799b54d722c95204b5c8b254b52d722c95296a8002799b52d0009a72
noncomputable def c2824trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x96a8002737e5958009bf304b204f171e5a92791cbfa6a49e472ff52c813c5c70024000f2fe5a927917b3a6a49e45ecf54c8000ca796a8000329e9aa0000ca700249e45ecc0092791cbf
noncomputable def c2824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320595) c2824trl c2824trr
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3662921529674) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9e01374f2200240018000), (unpackWindows 12 3 5 0xd535a96812d6a99d4b209669aa4b54a6a52d480090000), c2824t⟩
theorem c2824tll_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tll.values = true := by
  decide +kernel
theorem c2824tlr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tlr.values = true := by
  decide +kernel
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2862905628265) c2824tll c2824tlr (by decide +kernel) c2824tll_closed c2824tlr_closed
theorem c2824trl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824trl.values = true := by
  decide +kernel
theorem c2824trr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824trr.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320595) c2824trl c2824trr (by decide +kernel) c2824trl_closed c2824trr_closed
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3662921529674) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 19091843297
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3303ccc3f0c083c200c030c0304cce
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 19091843337
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f3bfce33383020f0bccefc3030c3c30c0c00c000cf0300c1
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0fc3f303cfcf3ffcff3f
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 19091843357
noncomputable def c2827tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3080cc100008030203c300c01000c0033000c3000c1
noncomputable def c2827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0330ff3800330c0cc3cce0033830ce0333833ce
noncomputable def c2827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2827tll c2827tlr
noncomputable def c2827trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc00f33c3cc0cf33cccc3f330f0ccfc330ccccff33
noncomputable def c2827trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0ccfc3f3f003fc0c3f3ffcc003f0c0fc3c3f
noncomputable def c2827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c2827trl c2827trr
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2827t⟩
theorem c2827tll_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tll.values = true := by
  decide +kernel
theorem c2827tlr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tlr.values = true := by
  decide +kernel
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2827tll c2827tlr (by decide +kernel) c2827tll_closed c2827tlr_closed
theorem c2827trl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827trl.values = true := by
  decide +kernel
theorem c2827trr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827trr.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c2827trl c2827trr (by decide +kernel) c2827trl_closed c2827trr_closed
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 19091843377
noncomputable def c2828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x20c08f0cfc300c13033c0c00c0330003030c
noncomputable def c2828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00cfcce0f38fcef0380ce0f0800e3038cce
noncomputable def c2828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2828tll c2828tlr
noncomputable def c2828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300ffcf30fccff3fccc0f3f0cc3333ccccf3
noncomputable def c2828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c2828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2828trl c2828trr
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2828t⟩
theorem c2828tll_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tll.values = true := by
  decide +kernel
theorem c2828tlr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tlr.values = true := by
  decide +kernel
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2828tll c2828tlr (by decide +kernel) c2828tll_closed c2828tlr_closed
theorem c2828trl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828trl.values = true := by
  decide +kernel
theorem c2828trr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828trr.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2828trl c2828trr (by decide +kernel) c2828trl_closed c2828trr_closed
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 19091843397
noncomputable def c2829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203043020308f0c00c03300c33f0c
noncomputable def c2829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc33f0ccfce333bcce0f3bfce
noncomputable def c2829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2829tll c2829tlr
noncomputable def c2829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30fc3f303cccf3f3ccff3
noncomputable def c2829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c2829trl c2829trr
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2829t⟩
theorem c2829tll_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tll.values = true := by
  decide +kernel
theorem c2829tlr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tlr.values = true := by
  decide +kernel
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2829tll c2829tlr (by decide +kernel) c2829tll_closed c2829tlr_closed
theorem c2829trl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829trl.values = true := by
  decide +kernel
theorem c2829trr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829trr.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c2829trl c2829trr (by decide +kernel) c2829trl_closed c2829trr_closed
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 19091843457
noncomputable def c2830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc07f3c3007c01f0f033c00c003c30f0f3c
noncomputable def c2830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0eff043023307cc13f043c2
noncomputable def c2830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2830tll c2830tlr
noncomputable def c2830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff3303cfcf33f3bfcefc38ccef33bc33
noncomputable def c2830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c2830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2830trl c2830trr
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2830t⟩
theorem c2830tll_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tll.values = true := by
  decide +kernel
theorem c2830tlr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tlr.values = true := by
  decide +kernel
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2830tll c2830tlr (by decide +kernel) c2830tll_closed c2830tlr_closed
theorem c2830trl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830trl.values = true := by
  decide +kernel
theorem c2830trr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830trr.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2830trl c2830trr (by decide +kernel) c2830trl_closed c2830trr_closed
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 19091843497
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff3bc330f38ccef338fce0c0bf3c030433c00c03303cf03c2
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330fc3f333cfcf33fccf3f
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 19091843537
noncomputable def c2832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00c00f00fc0f3c
noncomputable def c2832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3383c233383c13ff3ffc0304302
noncomputable def c2832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2832tll c2832tlr
noncomputable def c2832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f3ffcc0f3ff3bc33fccfcf3
noncomputable def c2832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2832trl c2832trr
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2832t⟩
theorem c2832tll_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tll.values = true := by
  decide +kernel
theorem c2832tlr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tlr.values = true := by
  decide +kernel
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2832tll c2832tlr (by decide +kernel) c2832tll_closed c2832tlr_closed
theorem c2832trl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832trl.values = true := by
  decide +kernel
theorem c2832trr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832trr.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2832trl c2832trr (by decide +kernel) c2832trl_closed c2832trr_closed
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 19091843557
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce3c0cc03c20c33833ce003040cc1000c0033c03cf00302
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc333f0fcfc00ff3cfccfff33c3cc0cf33f3cc303f
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 19091843577
noncomputable def c2834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203043020308f3c00c03300cf3f3c
noncomputable def c2834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0ccfce333bcce0f3bfce
noncomputable def c2834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2834tll c2834tlr
noncomputable def c2834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30fc3f303cccf3f3ccff3
noncomputable def c2834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c2834trl c2834trr
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2834t⟩
theorem c2834tll_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tll.values = true := by
  decide +kernel
theorem c2834tlr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tlr.values = true := by
  decide +kernel
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2834tll c2834tlr (by decide +kernel) c2834tll_closed c2834tlr_closed
theorem c2834trl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834trl.values = true := by
  decide +kernel
theorem c2834trr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834trr.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c2834trl c2834trr (by decide +kernel) c2834trl_closed c2834trr_closed
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 19091843597
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33fcccfce333bcceff380c10c08f3c00c033cfcf03c2
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff3f3cc3f330fff3f
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 19095091217
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333f0cc33ce0c3383cce0ff380f0d00c0800c1000c00c3000c3403c2
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc333f0c0fc3c3f0fcfcfcf33cfccf0f33fccc00f3033ccfff3
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 19107843257
noncomputable def c2837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c2330bcc23c08302cc0bf0230080c1c307c0c00c0c0cc007c02
noncomputable def c2837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffc3cfc3303cf03fc0cccfef3f80fe3f0bfc2c3f8c33
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2837t⟩
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tl.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tr.values = true := by
  decide +kernel
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 19107843277
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0b3c20308f02fc0b0c20c0b0c1c00bc0c00c0c0c0307302
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fc0f3c3ccc3f30cfcfe00cf0feff080fe33fbc33
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 19107843337
noncomputable def c2839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33fbc3303cc0c10c08c0c00c000cf0303c2
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  decide +kernel
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c2840M : Machine 4 := unpackMachine4 19107843477
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0b3c23308f02fc0bcc20c0b0c1f00bc3c00c0c3c0307302
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0fc0f3c3ccc3f30cfcfec0cf0feff080fe33fbc33
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 19107843537
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc083c2fff00c10f07cfc0ff3c3c00c03f033f0ffc
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc0f3f3fbc330fcc0ff
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 19111051217
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bc0d0c08cc100c30300307cc1
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f330ffcfe3cfbf3e33fbc33
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 19123843237
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33fbc3303cc0c10c080cc00c000c0f303c2
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 19123843297
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3303ccc3f0c083c200c03cc0304cfe
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 19123843337
noncomputable def c2845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00c03300033c0c
noncomputable def c2845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff8cfef3f83023f33fcc03043c2
noncomputable def c2845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2845tll c2845tlr
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ff3cfc33fccc0f30fccf3f
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2845t⟩
theorem c2845tll_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tll.values = true := by
  decide +kernel
theorem c2845tlr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tlr.values = true := by
  decide +kernel
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2845tll c2845tlr (by decide +kernel) c2845tll_closed c2845tlr_closed
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 19123843377
noncomputable def c2846tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c2846tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33f833e0f043020f08f3e
noncomputable def c2846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2846tll c2846tlr
noncomputable def c2846trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f3ffcc0f3fffbc33fccfcf3
noncomputable def c2846trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2846trl c2846trr
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2846t⟩
theorem c2846tll_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tll.values = true := by
  decide +kernel
theorem c2846tlr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tlr.values = true := by
  decide +kernel
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2846tll c2846tlr (by decide +kernel) c2846tll_closed c2846tlr_closed
theorem c2846trl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846trl.values = true := by
  decide +kernel
theorem c2846trr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846trr.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2846trl c2846trr (by decide +kernel) c2846trl_closed c2846trr_closed
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 19123843397
noncomputable def c2847tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203043c10c08fcc00c03f00f33fcc
noncomputable def c2847tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fff8c33f0cc3fe03f8cfef3f8ffe
noncomputable def c2847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2847tll c2847tlr
noncomputable def c2847trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcfff300ffcf3fccc0f333cc3f3
noncomputable def c2847trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c2847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2847trl c2847trr
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2847t⟩
theorem c2847tll_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tll.values = true := by
  decide +kernel
theorem c2847tlr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tlr.values = true := by
  decide +kernel
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2847tll c2847tlr (by decide +kernel) c2847tll_closed c2847tlr_closed
theorem c2847trl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847trl.values = true := by
  decide +kernel
theorem c2847trr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847trr.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2847trl c2847trr (by decide +kernel) c2847trl_closed c2847trr_closed
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 19123843477
noncomputable def c2848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3303ccc3f0c083c200c03fc0304cfe
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2848t⟩
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  decide +kernel
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 19123843497
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff0cc0f3f0fccfe0c083c2fff00300ff0ffc0307cfe
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 19123843537
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f83c10c083c23ff3ffc00c03f00ff00c1
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff03cc3f330fccff
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 19123843577
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83fe0c083c233fbffc03043fc00c03f03ff03c1
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc0f3fffbc330fcc0ff
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 19123843597
noncomputable def c2852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3c233fbcfefff00c100c03fc3ff0302
noncomputable def c2852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c2852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2852tl c2852tr
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2852t⟩
theorem c2852tl_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tl.values = true := by
  decide +kernel
theorem c2852tr_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tr.values = true := by
  decide +kernel
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2852tl c2852tr (by decide +kernel) c2852tl_closed c2852tr_closed
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 19127091217
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe03f34030200f080cc1000c00f300030403cd
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0c0fc3f3f003fcf3f33c0cc00f3033ccfff3
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
