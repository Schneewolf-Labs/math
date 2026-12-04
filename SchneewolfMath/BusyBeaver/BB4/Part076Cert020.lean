import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2095M : Machine 4 := unpackMachine4 10177799467
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30cf3cf0f3003cbc03300fccf00d03c34303c00003f000000c4f032
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 1815467
noncomputable def c2096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8c0df034c3230f3c3c0003c0000f0031
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2096t⟩
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  decide +kernel
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 1823467
noncomputable def c2097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23037c0df0c80310003c0030f000d
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2097t⟩
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  decide +kernel
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 78631467
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c0c4c0df037c3c0003c0030f0031
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003303bc0e000c00ec3c8cf2f3cb00e
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 398631467
noncomputable def c2099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc0e000c00ef0c80f2303bc0d0034c0d30f00003003c0000c4032
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2099t⟩
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  decide +kernel
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 1038631467
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30343310037f3cf0f0f3c00c7cc00300cc03c000003003c00fc00c3c
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333c0cc333f03800e303803303cbc32fccbf0d0c34f0d00cbcf2
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 1310631467
noncomputable def c2101t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c0c800f20c038003100003f0000c0f0f00d
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2101t⟩
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  decide +kernel
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 2590631467
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c0c800f20c038003100003f0000c0f0f00d
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 3870631467
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038000f000c8f032003c8003100037f0000000030000c0f0f00d
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 7710631467
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c0c800f20c038003100003f0000c0f0f00d
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 2) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 8990631467
noncomputable def c2105t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c0c800f20c038003100003f0000c0f0f00d
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2105t⟩
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  decide +kernel
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 10270631467
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038000f000c8f032003c8003100037f0000000030000c0f0f00d
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 14110631467
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038003f000c8f032003c8003100037f0000000030000c0f0f00d
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 2) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 20510631467
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3313c037f0fc0c3f0f0fc000c7f03c0ccf000c000003f0000c0f000fc
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03ffc038003f0c0fc0cf20c03800f23c0cbf0323c3c8f00e
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 2) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 21790631467
noncomputable def c2109tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3003300fcc003c00000003000fc003fc00
noncomputable def c2109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3034000d3c03400310c0f03c3c0c3f000f1
noncomputable def c2109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258240) c2109tll c2109tlr
noncomputable def c2109trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc80c323f0c8003200c34f30d00334f032
noncomputable def c2109trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcfc0e000fcf00e003c803f20c0383c0e
noncomputable def c2109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2109trl c2109trr
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2109t⟩
theorem c2109tll_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tll.values = true := by
  decide +kernel
theorem c2109tlr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tlr.values = true := by
  decide +kernel
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258240) c2109tll c2109tlr (by decide +kernel) c2109tll_closed c2109tlr_closed
theorem c2109trl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trl.values = true := by
  decide +kernel
theorem c2109trr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109trr.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2109trl c2109trr (by decide +kernel) c2109trl_closed c2109trr_closed
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 23070631467
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c0c800f20c038003100003f0000c0f0f00d
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 2622631467
noncomputable def c2111t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f800cf000c8f032003c8003100037f0000000030000c0f0f00d
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2111t⟩
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  decide +kernel
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 7742631467
noncomputable def c2112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4303c0f0f0003100c03f30000003f000ff003f0c0
noncomputable def c2112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf003c8303e0f0f8fc323f034f30d3c0c8f332
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2112t⟩
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tl.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tr.values = true := by
  decide +kernel
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 10302631467
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x34f00d0f0f3f0c00c0f00031fcc03fc000cc03f0000000030000f00030c0
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3e0033c00f200cc8f3320c0f8f032030c8f30d3f034030d000c8fc32
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 2) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 14142631467
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3c0c800f20c0f8003100003f0000c0f0f00d
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 2) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 16702631467
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3c0c800f20c0f8003100003f0000c0f0f00d
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 2) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 20542631467
noncomputable def c2116tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff00ffc00ff033fc3cff0303c0fcf003c000003f00003f03f0fc
noncomputable def c2116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f23ffc8f032003c80cf203cc4f00d3fff3fffc000c7f00d
noncomputable def c2116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2116tll c2116tlr
noncomputable def c2116trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffeffff8f3fefcff83ffe3c3fbf0fe3c0fbf03e0c3f833fe
noncomputable def c2116trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c2116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c2116trl c2116trr
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2116t⟩
theorem c2116tll_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tll.values = true := by
  decide +kernel
theorem c2116tlr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tlr.values = true := by
  decide +kernel
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2116tll c2116tlr (by decide +kernel) c2116tll_closed c2116tlr_closed
theorem c2116trl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trl.values = true := by
  decide +kernel
theorem c2116trr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trr.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c2116trl c2116trr (by decide +kernel) c2116trl_closed c2116trr_closed
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 21822631467
noncomputable def c2117tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff03ff000cf03f3c00f003fc00000003000fc0003f00
noncomputable def c2117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0d00fc4000d3c0343ffc0c0f03c3c0cff00031
noncomputable def c2117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262080) c2117tll c2117tlr
noncomputable def c2117trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff32030c8fc3203cc8003203c34ff0d03f34f032
noncomputable def c2117trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3fff800ff0cffcf0fe03fc8303e0f0f8f3fe
noncomputable def c2117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2117trl c2117trr
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 3 3 2 0xf0c0), c2117t⟩
theorem c2117tll_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tll.values = true := by
  decide +kernel
theorem c2117tlr_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tlr.values = true := by
  decide +kernel
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262080) c2117tll c2117tlr (by decide +kernel) c2117tll_closed c2117tlr_closed
theorem c2117trl_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117trl.values = true := by
  decide +kernel
theorem c2117trr_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117trr.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2117trl c2117trr (by decide +kernel) c2117trl_closed c2117trr_closed
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 2) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 1285039467
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034c3100c7031f0c703c30f3c00000300000f3c3c
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f333bccec03fcf2033b0f2f0c80f233cb0ce
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 1294639467
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037c3230c7c313037c3c00c7c00000300030f3031
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcce003f00f033b0cec3c8cf2f3c8cce
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 1301039467
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3100c4c313cf3c3c0cf3f3cf303300fc03c0000030000c00c3c
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3380ce333800f33cbf3203cbf0df034f0df0cbcf2
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 1304239467
noncomputable def c2121tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8f5d2fa25400774bfa95001dc000a543b15ea5f42000312fda4c23d70008950ec56297d080003cbf6894ec560001083b15800040800000000400f158000100000e000a253b15a25f420
noncomputable def c2121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4bf628101e2000a8b4f1eff528fc3c7bf44a3f0003fed28fc00000008a07b15ea5f4683c7a014a3f3b158a5f4683c56897f560f15ea5fd58ec56897d1a0f1e81128fc
noncomputable def c2121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036574391640) c2121tll c2121tlr
noncomputable def c2121trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x297ec780006a5fb1e0001697ce0800000453820001fb14e08078800058a000f2fd9914f1efd12fb9000ffd4bee40038052fb98f632fa28b4078cbfaa2d3c7a044bee40007ed2fe1
noncomputable def c2121trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1efd14747000ffd51d1c003805474701e2897edd80007eccc1f3c7a0451d1c0788a5feda01e2897fb68078cbf65ca8f62002172a3d8cbe85ca8f632fe9728078ea5feda
noncomputable def c2121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2463297971658) c2121trl c2121trr
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2463297997357) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x352fa25f14bf2fea5fb7f52fda5f448089005297d000200010000), (unpackWindows 5 3 5 0x1e3d8f6203c40038000), c2121t⟩
theorem c2121tll_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tll.values = true := by
  decide +kernel
theorem c2121tlr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tlr.values = true := by
  decide +kernel
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036574391640) c2121tll c2121tlr (by decide +kernel) c2121tll_closed c2121tlr_closed
theorem c2121trl_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121trl.values = true := by
  decide +kernel
theorem c2121trr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121trr.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2463297971658) c2121trl c2121trr (by decide +kernel) c2121trl_closed c2121trr_closed
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 2) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2463297997357) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 1317039467
noncomputable def c2122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c4c31f0c4c3c0003000f003c3c
noncomputable def c2122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfef0c80f203fbcfe
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tl.values = true := by
  decide +kernel
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122tr.values = true := by
  decide +kernel
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 1320239467
noncomputable def c2123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c31f0c4c3c0003000f000031
noncomputable def c2123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfef0c80f203fbcfe
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  decide +kernel
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 1323439467
noncomputable def c2124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d30c7c313034c3c0003000f000031
noncomputable def c2124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f800f303c0fe03c8c3ef0f8cfe
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tl.values = true := by
  decide +kernel
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124tr.values = true := by
  decide +kernel
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 1326639467
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c31f0c4c3c0003000f000031
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303ccfef0c80f203fbcfe
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 1333039467
noncomputable def c2126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc00f03fc00c033000003000f003f00
noncomputable def c2126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313ff3ffc00c7cfc3cf3f3c33f03fc
noncomputable def c2126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2126tll c2126tlr
noncomputable def c2126trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbf3203cbcf23c37f0d0cc4c0df037c32
noncomputable def c2126trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffff800f303fcfefcf80fe33f8ffe
noncomputable def c2126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2126trl c2126trr
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2126t⟩
theorem c2126tll_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tll.values = true := by
  decide +kernel
theorem c2126tlr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tlr.values = true := by
  decide +kernel
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2126tll c2126tlr (by decide +kernel) c2126tll_closed c2126tlr_closed
theorem c2126trl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trl.values = true := by
  decide +kernel
theorem c2126trr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trr.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2126trl c2126trr (by decide +kernel) c2126trl_closed c2126trr_closed
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 1339439467
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037c3230c7c313034cfc3ff3c00000300030f0031
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cffefff800f33fbcfe0fcbc3e03f83fe
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 2561839467
noncomputable def c2128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f33cbc3203cbcf23034031c0c4c3c0003c00f0f3c0d
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2128t⟩
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  decide +kernel
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 4225839467
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034303c000c4000d3c003f000000003000cc000003c
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00030c00c000f0c0c8f0323c0340032300c800f2
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 4289839467
noncomputable def c2130t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c300f003c8c0323c0c8000330034003100037f0000000330000c0f0f00d
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c2130t⟩
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 2) c2130t.values = true := by
  decide +kernel
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 5185839467
noncomputable def c2131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c0c4c0df037c3c0003c0030f0031
noncomputable def c2131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303c003c3c8cf2f3cb003
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2131t⟩
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tl.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131tr.values = true := by
  decide +kernel
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 5505839467
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f000fc3203cb00330340310037c000000c0030f3c0d
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 5633839467
noncomputable def c2133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034c3c0000c00f000031
noncomputable def c2133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c00330cbc3203cb003
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2133t⟩
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  decide +kernel
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 6145839467
noncomputable def c2134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d00c4f3cfcf033130f0cc0f303f000003c000303c3c
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f333c0cc333003c0f2f3cbc323c37f0dfcc8033
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2134t⟩
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tl.values = true := by
  decide +kernel
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 1) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 6273839467
noncomputable def c2135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c03333cbcf2c0cfc323037c0df0f0000f000c3c00c40f2
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2135t⟩
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  decide +kernel
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 7681839467
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f03c8c32f0c800f3037c3c00c403c0003c0030f3c0d
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 9025839467
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c003f0c80f2003c00d3034c3c0003c0000c7c0d
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 9089839467
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c003f0c80f2003c00d3034c3c0003c0000c7c0d
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 9153839467
noncomputable def c2139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03c8032f0c800330340310037c000000c0030f3c0d
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2139t⟩
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  decide +kernel
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 9217839467
noncomputable def c2140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c003f0c80f2003c00d3034c3c0003c0000c7c0d
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2140t⟩
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  decide +kernel
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 9345839467
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c003f0c80f2003c00d3034c3c0003c0000c7c0d
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 9409839467
noncomputable def c2142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c003f0c80f2003c00d3034c3c0003c0000c7c0d
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2142t⟩
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  decide +kernel
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 9473839467
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03c8032f0c800330340310037c000000c0030f3c0d
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 9537839467
noncomputable def c2144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c003f0c80f2003c00d3034c3c0003c0000c7c0d
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2144t⟩
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  decide +kernel
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 9665839467
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc3203c800f30340310037c000000c0030f3c0d
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 9793839467
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cfc3203c800ff03400d3034c3c0003c0000c4c32
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 9857839467
noncomputable def c2147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f30cc0f200cfc33f03400d3034c3c0003c0000c7c32
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2147t⟩
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  decide +kernel
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 9985839467
noncomputable def c2148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc400d3cf3f3c00c7cc030f3f000003c000303c3c
noncomputable def c2148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcf200cc00ff0cbf32f034f0dfc340f2
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2148t⟩
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tl.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148tr.values = true := by
  decide +kernel
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 10113839467
noncomputable def c2149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c033f0c80f2003c00d3034c3c0003c0000c7c0d
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2149t⟩
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  decide +kernel
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 10177839467
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03cc0f200cc3f3f03400d3034c3c0003c0000c7c32
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 10245039467
noncomputable def c2151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0c800f200038003100003f0000c0f0f00d
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2151t⟩
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 2) c2151t.values = true := by
  decide +kernel
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 10248239467
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0c800f200038003100003f0000c0f0f00d
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 2) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 10261039467
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0c800f200038003100003f0000c0f0f00d
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 2) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 10264239467
noncomputable def c2154t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0c800f200038003100003f0000c0f0f00d
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2154t⟩
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 2) c2154t.values = true := by
  decide +kernel
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 10293039467
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3313c037f0fc0c3f0f0fc000c7f03c0ccf000c000003f0000c0f000fc
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03ff00f3c0fbf03e0c03c0cf2000f800f23c0cbf0323c3c8303e
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 2) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 10299439467
noncomputable def c2156t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3c0c800f2000f8003100003f0000c0f0f00d
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c2156t⟩
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156t.values = true := by
  decide +kernel
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 11585839467
noncomputable def c2157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c8003003cc0df034c3c0003c0000c7c32
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2157t⟩
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  decide +kernel
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 11905839467
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c8003003cc0df034c3c0003c0000c7c32
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 11969839467
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c8003003cc0df034c3c0003c0000c7c32
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 12033839467
noncomputable def c2160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03c8032f0c800330340310037c000000c0030f3c0d
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2160t⟩
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  decide +kernel
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 12545839467
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7c3c3cf3f3c0303cc00003c00fc00c3c
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcf200cc00ff0cbf32f034f0dfc340f2
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 12673839467
noncomputable def c2162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c8033003cc0df034c3c0003c0000c7c32
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  decide +kernel
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 14145839467
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f000fc3203c803f30340310037c000000c0030f3c0d
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 14465839467
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f000fc3203c803f30340310037c000000c0030f3c0d
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 14529839467
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f000fc3203c803f30340310037c000000c0030f3c0d
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 14593839467
noncomputable def c2166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f03c8032f0c800330340310037c000000c0030f3c0d
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2166t⟩
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  decide +kernel
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 15105839467
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc4f3c30f3c3cfcf3f000303c000000c003c03cc0
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3c803300ffc32fcc8f0d3037c0dfc340f2
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 15233839467
noncomputable def c2168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00cfc3203c803f30340310037c000000c0030f3c0d
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2168t⟩
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  decide +kernel
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 15297839467
noncomputable def c2169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc0f303c80330fcfc0d0034c0d30f00003003c0000c7c32
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2169t⟩
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  decide +kernel
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 15365039467
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d30cbc31c0c4c313034c3cf0f003c0003c00c0f0031
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff33803fc0fc0cec338cf203cb0f2f3c8cce
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 15374639467
noncomputable def c2171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0df0c8c31f0c4c0df0f00310003c0030f3031
noncomputable def c2171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcce00ff03f033b0cec3c8cf2f3c8cce
noncomputable def c2171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2171tl c2171tr
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2171t⟩
theorem c2171tl_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tl.values = true := by
  decide +kernel
theorem c2171tr_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171tr.values = true := by
  decide +kernel
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2171tl c2171tr (by decide +kernel) c2171tl_closed c2171tr_closed
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 15381039467
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f31f0c4f3100c4f3cfcf0c31f0f3cc030f03000003c00fc0033c
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3380ce333803f33cbf3203cbf0df034f0df0cbcf2
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 15397039467
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c31f0c7c3c0003c0030f0031
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfef0c80f203fbcfe
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 15400239467
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfe03c80fef3fbc0df0c4c0d00c4000f000c3c30c7c32
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 15403439467
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c4c0df0340310003c0030f0c31
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fccfe30fbc3e03fbcfe
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 15406639467
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfe03c80fef3fbc0df0c4c0d00c4000f000c3c30c7c32
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 15413039467
noncomputable def c2177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c2177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c7c310cc7ffcf3f03fc3ff0031
noncomputable def c2177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2177tll c2177tlr
noncomputable def c2177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2fcc80f2f3cbf0d3037c0d3c37c32
noncomputable def c2177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffff803f30ffcfefcf80fe33f8ffe
noncomputable def c2177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2177trl c2177trr
noncomputable def c2177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2177tl c2177tr
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2177t⟩
theorem c2177tll_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tll.values = true := by
  decide +kernel
theorem c2177tlr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tlr.values = true := by
  decide +kernel
theorem c2177tl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2177tll c2177tlr (by decide +kernel) c2177tll_closed c2177tlr_closed
theorem c2177trl_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177trl.values = true := by
  decide +kernel
theorem c2177trr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177trr.values = true := by
  decide +kernel
theorem c2177tr_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2177trl c2177trr (by decide +kernel) c2177trl_closed c2177trr_closed
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2177tl c2177tr (by decide +kernel) c2177tl_closed c2177tr_closed
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 15419439467
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0df0c8c31f0c4c0d33f0ffc0003c0030f0031
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefff803f33fbcfe0fcbc3e03f83fe
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 16641839467
noncomputable def c2179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c80f200fcc0df034c3c0003c0000c4c32
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2179t⟩
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  decide +kernel
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 18305839467
noncomputable def c2180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc03f0c80f2f00fc0d00c4c0d30f0000f00003cf0f0c32
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2180t⟩
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 1) c2180t.values = true := by
  decide +kernel
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 18369839467
noncomputable def c2181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f300c0f2000fc03f03400d3034c3c0003c0000c7c32
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2181t⟩
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  decide +kernel
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 20485039467
noncomputable def c2182tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d32c021a8d10000021a45e380074c869178e0b8d721a448202e35c00002080e4cb21a448200074c869164b0000009a4591c0001cc7424c500007691793143932c000020200000000002001d32c00000800000078c742000001c00024c50e4cb00000820
noncomputable def c2182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x39369121a2d00e4c000868b5339300021a2d00001a45e140400000000850100000c742140401d300009a2d1d33802144e10b8d721a448780003800944e1136646912146801990000251a13664000214681d32d178c8dd074ce44851384
noncomputable def c2182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128416376857412) c2182tll c2182tlr
noncomputable def c2182trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x74d94486a44600064009a911874d90086a4460074de31d2c28000045e147020074c00002c2932e3691797320000000851c0874d9008521911d3651214864532e369121a5d0001da45e313532e300021a5d0006400948644000074214702
noncomputable def c2182trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x74cb4486918f1d339121a453c74cb0086918f1d338021a453c00070026914f00038021a453c000e4486914f0074c86912de932e30002176a4cb8da4485da8000009484e664ce4c00082d49339369120b520074c85213998000045e31d1f
noncomputable def c2182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3929895111506) c2182trl c2182trr
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 338183192713773) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1a45e78c75121a00868009a44850021400250869145e31a44800020c742000080000), (unpackWindows 11 3 6 0x132e31d36400194ce4c03930074c74ce0003874cb0001c0000), c2182t⟩
theorem c2182tll_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tll.values = true := by
  decide +kernel
theorem c2182tlr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tlr.values = true := by
  decide +kernel
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128416376857412) c2182tll c2182tlr (by decide +kernel) c2182tll_closed c2182tlr_closed
theorem c2182trl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trl.values = true := by
  decide +kernel
theorem c2182trr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trr.values = true := by
  decide +kernel
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3929895111506) c2182trl c2182trr (by decide +kernel) c2182trl_closed c2182trr_closed
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 338183192713773) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 20488239467
noncomputable def c2183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f00c00003c00fc03cc0
noncomputable def c2183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4331ccc403103f0cfcf3f3031
noncomputable def c2183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2183tll c2183tlr
noncomputable def c2183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233cbc32f034f0dfc37f32
noncomputable def c2183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf0effc8c0ef03bf0e
noncomputable def c2183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2183trl c2183trr
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2183t⟩
theorem c2183tll_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tll.values = true := by
  decide +kernel
theorem c2183tlr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tlr.values = true := by
  decide +kernel
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2183tll c2183tlr (by decide +kernel) c2183tll_closed c2183tlr_closed
theorem c2183trl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183trl.values = true := by
  decide +kernel
theorem c2183trr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183trr.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2183trl c2183trr (by decide +kernel) c2183trl_closed c2183trr_closed
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 20501039467
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30340310cc4cfcfcf00fcf3f3c3c00f0c3c0300000f003f00f300f3c
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f3c38c0ef03bf0e03c8f32fcc8c323c37f0df0cbcf2
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 20510639467
noncomputable def c2185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc433133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c2185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffc3bc0e3c3803ff3cbf3203cbf0df034f0df0c8c0e
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2185t⟩
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  decide +kernel
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 20517039467
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc433133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffcfbc3e3cf803ff3cbf3203cbf0df034f0df0c8c3e
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 20520239467
noncomputable def c2187tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf00c00003c00fc03cc0
noncomputable def c2187tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dfcc7cf13037c3133f3cfc00c4331
noncomputable def c2187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2187tll c2187tlr
noncomputable def c2187trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ef3c8c3ef0fbf32fc37ccdf0c80f2
noncomputable def c2187trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffffe33fbcfe3ff803f
noncomputable def c2187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2187trl c2187trr
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2187t⟩
theorem c2187tll_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tll.values = true := by
  decide +kernel
theorem c2187tlr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tlr.values = true := by
  decide +kernel
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2187tll c2187tlr (by decide +kernel) c2187tll_closed c2187tlr_closed
theorem c2187trl_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187trl.values = true := by
  decide +kernel
theorem c2187trr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187trr.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2187trl c2187trr (by decide +kernel) c2187trl_closed c2187trr_closed
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 1) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 20523439467
noncomputable def c2188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc433133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c2188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffcfbc3e3cf803ff3cbf3203cbf0df034f0df0c8c3e
noncomputable def c2188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2188tl c2188tr
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2188t⟩
theorem c2188tl_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tl.values = true := by
  decide +kernel
theorem c2188tr_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188tr.values = true := by
  decide +kernel
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 1) c2188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2188tl c2188tr (by decide +kernel) c2188tl_closed c2188tr_closed
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 20533039467
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc433133f3f3c03f3cfcf0f3cc030f3f000003c000300f3c
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffcfbc3e3cf803ff3cbf3203cbf0df034f0df0c8c3e
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 1) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 20539439467
noncomputable def c2190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c0303cc00003c00fc03fc0
noncomputable def c2190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d0cc4c0df037ffc33f3cfc3ff0031
noncomputable def c2190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2190tll c2190tlr
noncomputable def c2190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf2f0cbf3203c83f2
noncomputable def c2190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffff803f30fc3fe03f8cfef3f8ffe
noncomputable def c2190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2190trl c2190trr
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2190t⟩
theorem c2190tll_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tll.values = true := by
  decide +kernel
theorem c2190tlr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tlr.values = true := by
  decide +kernel
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2190tll c2190tlr (by decide +kernel) c2190tll_closed c2190tlr_closed
theorem c2190trl_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190trl.values = true := by
  decide +kernel
theorem c2190trr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190trr.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2190trl c2190trr (by decide +kernel) c2190trl_closed c2190trr_closed
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 1) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 20542639467
noncomputable def c2191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3fc030f3c3c0303cc00003c00fc003c0
noncomputable def c2191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c343313037c0d3ff3ffc33f3cfc0ff0031
noncomputable def c2191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2191tll c2191tlr
noncomputable def c2191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3fbc3e3cfbf3ef3cbff2f0cbf3203c8c3e
noncomputable def c2191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fffff803f30fccff
noncomputable def c2191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2191trl c2191trr
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2191t⟩
theorem c2191tll_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tll.values = true := by
  decide +kernel
theorem c2191tlr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tlr.values = true := by
  decide +kernel
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2191tll c2191tlr (by decide +kernel) c2191tll_closed c2191tlr_closed
theorem c2191trl_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trl.values = true := by
  decide +kernel
theorem c2191trr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191trr.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2191trl c2191trr (by decide +kernel) c2191trl_closed c2191trr_closed
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 1) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 21825839467
noncomputable def c2192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaeea055b6f0f16d9f6dbc3c5a055b6f1bba8056dbcaeea015b6f1bba8156dbcaeea00014a000380028946eea00014a1bba800050800000000400f168000100aeea0001420f168056dbc
noncomputable def c2192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8b76002ad5775d800ab5501e2ab3ecd400059f2ca101e2000acd4078becfb3500002b3ec74003d9f28e400000008a040042acf958aeeb67db6f00040acf9580010fb3e5600003ecfb1d
noncomputable def c2192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905583418812) c2192tll c2192tlr
noncomputable def c2192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdd76002ab6a2dd8acfadadd76000ab68078becf6ca8b76000ab6a2dd800aada01e22b3db280003e5938201e20001a2b75dbecfb55dd76ab3ed562ddbecfb5500000114e08078aacf6ca
noncomputable def c2192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1bbad9f67efaeeb67d9fbebba81567ef3c5a0559fbdbba81567ef3c5b67d9fbc00059f6403000e0159f1e2ddbecfada8b76ab3eb6b75daacfadadd76fb3eb68003d9f67c7
noncomputable def c2192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804681272026) c2192trl c2192trr
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2395965553493) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2cfb015600ad67c9f67aacf159e00280010000), (unpackWindows 8 3 5 0xdd7716eebbab77501e278b40038000), c2192t⟩
theorem c2192tll_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tll.values = true := by
  decide +kernel
theorem c2192tlr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tlr.values = true := by
  decide +kernel
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905583418812) c2192tll c2192tlr (by decide +kernel) c2192tll_closed c2192tlr_closed
theorem c2192trl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192trl.values = true := by
  decide +kernel
theorem c2192trr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192trr.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804681272026) c2192trl c2192trr (by decide +kernel) c2192trl_closed c2192trr_closed
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2395965553493) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 21953839467
noncomputable def c2193t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcf032003c80303000c4f00d00003f0000c0f000cd
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2193t⟩
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 2) c2193t.values = true := by
  decide +kernel
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 22145839467
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c034303c0f0f00031ff003f30000003f00003003f0c0
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f003c803030c0fcfc323cc3400cd3c0c8f332
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 2) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 22209839467
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0343c3c000c40c31fcc03f0c000003f000ff000303c
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f003c803030c0fcfc323cc3400cd3c0c8f332
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 2) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 22273839467
noncomputable def c2196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xd3c0343c3cfc300303c000c7fc000cc03f0000000030000f003f300
noncomputable def c2196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fc00033ccc800f200c0cf032030c800cd3f034f30d000c8fc32
noncomputable def c2196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2196tl c2196tr
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2196t⟩
theorem c2196tl_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tl.values = true := by
  decide +kernel
theorem c2196tr_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196tr.values = true := by
  decide +kernel
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2196tl c2196tr (by decide +kernel) c2196tl_closed c2196tr_closed
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 22337839467
noncomputable def c2197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0343c3c000c4f00dfcc03f0c000003f000ff000303c
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc0c0300c0c303f3ccc800f200334f0323f0c80003
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2197t⟩
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  decide +kernel
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 22465839467
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x34f00d0f0f3f0c00c0f00031fcc03fc000cc03f0000000030000f00030c0
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fc0c33003c8003300cccf0323f0c8f30d3f034030d00334f332
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 22785839467
noncomputable def c2199tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27998154cbc6de747d32f27998054cbc9e6600014a1b798054cbc6de605532f00038002894000f448a2500003e8910000000000400f1680001009e660001420f16d1f4ba4
noncomputable def c2199tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xccf2aa3e9362dbbe8fa4dccf2002a9362dbaa8fa4dbcf2aa3e9340788002a3501e2fa3e8d40000a8fa1d00000008a0400051222810000fa3e876f3c800aa4d
noncomputable def c2199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721350372540) c2199tll c2199tlr
noncomputable def c2199trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x333c8a8f9d28b6eaa3e74a2db8a8f9d2bcf2002a74b33c800a9d2bcf22a3e748078be8968abcf2000a7480002445382ccf2fa3e934000004538201e20001a2b33c80029d2
noncomputable def c2199trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6de747d1f9e799d1f47e73c5b47d1f7db7981547e79e660551f9c00051f4483000e0151f1ef3cbe8f9d2ccf2aa3e74a2dbbe8f9d2ccf2fa3e748003d1f47c7
noncomputable def c2199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3246100380114) c2199trl c2199trr
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3246121351757) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x147d00aa00547d1eaa3c547800a7d1344880010000), (unpackWindows 9 3 5 0x6679bcf316de799b6f301e278b40038000), c2199t⟩
theorem c2199tll_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tll.values = true := by
  decide +kernel
theorem c2199tlr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tlr.values = true := by
  decide +kernel
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721350372540) c2199tll c2199tlr (by decide +kernel) c2199tll_closed c2199tlr_closed
theorem c2199trl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trl.values = true := by
  decide +kernel
theorem c2199trr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199trr.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3246100380114) c2199trl c2199trr (by decide +kernel) c2199trl_closed c2199trr_closed
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3246121351757) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 22913839467
noncomputable def c2200tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27998154cbc3de747d32f0f798054cbc9e6601532f0f798154cbc000e000a250003d1f4ba400000000400f1680001009e6600014227998000528
noncomputable def c2200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7bbe8fa4dbcf2fa3e93407baa8fa4dbcf2aa3e93733caa8fa4d01e2000a8d6f3c800aa4d00000008a040000a8fa1d0000fa3e87733c800aa4d
noncomputable def c2200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721350372540) c2200tll c2200tlr
noncomputable def c2200trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x333c8a8f9d201eeaa3e74b33c800a9d201ee2a3e74af3c8a8f9d2bcf2000a74b33c80029d200000114e080003e8938201e20001a2af3c800a9d2
noncomputable def c2200trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf79d1f47e79e6747d1f9c003d1f47df3de60551f9e79981547e7ccf2fa3e74800051f4483ccf2aa3e74807bbe8f9d2bcf2fa3e74800380547c7
noncomputable def c2200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3246100380114) c2200trl c2200trr
noncomputable def c2200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520999258701) c2200tl c2200tr
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x51f402a80151f47aa8f151e00280010000), (unpackWindows 8 3 5 0xccf379e407bcf333de603c40038000), c2200t⟩
theorem c2200tll_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tll.values = true := by
  decide +kernel
theorem c2200tlr_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tlr.values = true := by
  decide +kernel
theorem c2200tl_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721350372540) c2200tll c2200tlr (by decide +kernel) c2200tll_closed c2200tlr_closed
theorem c2200trl_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200trl.values = true := by
  decide +kernel
theorem c2200trr_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200trr.values = true := by
  decide +kernel
theorem c2200tr_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3246100380114) c2200trl c2200trr (by decide +kernel) c2200trl_closed c2200trr_closed
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520999258701) c2200tl c2200tr (by decide +kernel) c2200tl_closed c2200tr_closed
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 22977839467
noncomputable def c2201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30c0fc0cf3003c8033300fccf00d00334303c00003f000000c4f032
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2201t⟩
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 2) c2201t.values = true := by
  decide +kernel
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 23045039467
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c0c4c0df034c3cf0f003c0003c00c0f0031
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcce00ff03f033b0cec3c8cf2f3c8cce
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 23054639467
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23037c0df0cbc3c0003c0030f0031
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffccef3c80ce333803f
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 23061039467
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df037f3c0cf0f3c00c7cc030f03000003c00fc03c3c
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f333bcce00fccf2f3cbf32fc37c3203c80ce
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 23064239467
noncomputable def c2205tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1e8054fbc3c7a0453ef3bf98a8f420efe68a3d083bf9ea8f420000e000a250003d1f689400000000400f158000100efe60001023bf98000420
noncomputable def c2205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x51f628101e2000a8b7bf9a28f468efe7aa3d1a000000022813fe7aa3f560003beccfe43c7afd53ef0ff98a8fd583fe68a3f563bf98a8f468
noncomputable def c2205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039043481532) c2205tll c2205tlr
noncomputable def c2205trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7fd1f69b28f7e000a748078800058a00002a3ec780006a8fb1e00000114e080003ec53828f7e00229363dfd1e8a4d01ff47ea9340005999382
noncomputable def c2205trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf1ebd147ff000efd51ffc0003eccc9f000e0151f1cf1e81147ff01e28a3fb68078ea8feda8f7f47a274a3dfd1fa9d201e22a3fb68078a28fb76
noncomputable def c2205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2465177045458) c2205trl c2205trr
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025467973) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x28fd51f67ea8f45008a0054d51e8a3c547becca3d000200010000), (unpackWindows 6 3 5 0x23df80ff3c7a03c40038000), c2205t⟩
theorem c2205tll_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tll.values = true := by
  decide +kernel
theorem c2205tlr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tlr.values = true := by
  decide +kernel
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039043481532) c2205tll c2205tlr (by decide +kernel) c2205tll_closed c2205tlr_closed
theorem c2205trl_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205trl.values = true := by
  decide +kernel
theorem c2205trr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205trr.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2465177045458) c2205trl c2205trr (by decide +kernel) c2205trl_closed c2205trr_closed
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 2) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025467973) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 23077039467
noncomputable def c2206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33f80f203fbcfef0340313034c3c0003c00f0f3c32
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2206t⟩
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 1) c2206t.values = true := by
  decide +kernel
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 23080239467
noncomputable def c2207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33f803ff0c8c0df034c3c0003c0000c40f2
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2207t⟩
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 1) c2207t.values = true := by
  decide +kernel
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 23083439467
noncomputable def c2208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccfef0f80fef3f80f2f037c3200c4000f000c3c3034c3e
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2208t⟩
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 1) c2208t.values = true := by
  decide +kernel
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 23086639467
noncomputable def c2209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33f803ff0c8c0df034c3c0003c0000c40f2
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2209t⟩
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  decide +kernel
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 23093039467
noncomputable def c2210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c2210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340310cc4ffc33f3cfc0ff3ffc
noncomputable def c2210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2210tll c2210tlr
noncomputable def c2210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcf2ffcbf323c37f0df0c80f2
noncomputable def c2210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcffe03f8cfef3fbffe
noncomputable def c2210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2210trl c2210trr
noncomputable def c2210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2210tl c2210tr
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2210t⟩
theorem c2210tll_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tll.values = true := by
  decide +kernel
theorem c2210tlr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tlr.values = true := by
  decide +kernel
theorem c2210tl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2210tll c2210tlr (by decide +kernel) c2210tll_closed c2210tlr_closed
theorem c2210trl_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210trl.values = true := by
  decide +kernel
theorem c2210trr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210trr.values = true := by
  decide +kernel
theorem c2210tr_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2210trl c2210trr (by decide +kernel) c2210trl_closed c2210trr_closed
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2210tl c2210tr (by decide +kernel) c2210tl_closed c2210tr_closed
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 23099439467
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c0df037c3233f0ffc0003c0030f0031
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffffe00fcc3ff3f83fef0f80fe33f8ffe
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 24705839467
noncomputable def c2212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4303c0f0f0003103c03ff0000003f000ff003f3c0
noncomputable def c2212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc03c30c0fc3c3f3f0c8ff323f034ff0d3c0c800f2
noncomputable def c2212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2212tl c2212tr
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c2212t⟩
theorem c2212tl_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tl.values = true := by
  decide +kernel
theorem c2212tr_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212tr.values = true := by
  decide +kernel
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 2) c2212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2212tl c2212tr (by decide +kernel) c2212tl_closed c2212tr_closed
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 24833839467
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c034fc0d000c4303c0f0f0000d0cf03fc00ffc03f0000000030000f003f3c0
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f003fc03c30000c0c030c0fc0f323fcc8f0323fc3400323f0c800f2
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 2) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
