import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2374M : Machine 4 := unpackMachine4 12680773207
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23cc80f2cff733dc3f4c32c0f40310cc4cc000000c03f0033d
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fffcff33f3cc0333338fcef0cc00f
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 24200773207
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4c320cf733dc3f40310cc4cc000000c03f0303d
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcffc33fccccce33c8ff23f3bcf3
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 25480773207
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23cc8cf2cff733dc3f4c32c0f40310cc4cc000000c03f0033d
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ffffcfcf30fcfc333338fcefccfc3f
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 8847093207
noncomputable def c2377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccef0cc00d0000c0000c4c32
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2377t⟩
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  decide +kernel
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 8847109207
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3338c33f0cc03230c80310000c0000340ce
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 15247093207
noncomputable def c2379t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc30320c338f033000c4000d000003000cc000c00d
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2379t⟩
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  decide +kernel
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 21647093207
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c323cc80310000cc03f0030d
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ffff3f0cff33f3cf03f
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 21647101207
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c323cc80310000cc03f0030d
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ffff3f0cff33f3cf03f
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 21647133207
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef0cc33d0000cc000c4c32
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 2453445227
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7f0c00c4c31c30030c00030000300f0c
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cccef33bc33f0c8cf23cc7f3130cbcf2
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 3733445227
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7f0c00c70310c3330c00000c0c300f0c
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f333bccef0cccf23cc7f3130cbcf2
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 6293445227
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31fc300310cc430c00000c0c300f0c
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cccce30c8cf2f3cbcce
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 8853445227
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c430c3c33f0cc300c0c00030000303c0c
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fcf2333bcce30cbc320cc4f31fcc4cf2
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 11413445227
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f33c8c0e33380310cc400c00000c00c30c32
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 12693445227
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cccce00cc00f03c833130c830c00000c000c4cf2
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 16533445227
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fc30031f0c430c00000c0c300f0c
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cccf2fcc4c32f0cbcf2
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 17813445227
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31fc300310cc430c00000c0c300f0c
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffccef0cfcf230cbc3233c8cce
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 19093445227
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7f0c00c430c00000c0c300f0c
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffccef0cfcf2fcc4c3233c8cce
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 21653445227
noncomputable def c2392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f333bc3330c8331ccc4cf200c730c333300c00000c00c33031
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2392t⟩
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  decide +kernel
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 24213445227
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2333bc3300c433100000c00c30c32
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 25493445227
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c830c00000c00f00031
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f333bc330fcccff
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 1173445247
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8c0e3338031000000c0c300f1
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 2453445267
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31fc30031c0c730c00030000c30f0c
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fccef0cf0f230cbc3203c8cce
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 3733445267
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2333bc3300c7031000030ccc30c32
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 6293445267
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c703130c8f0c000030ccc33f0c
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fcce33cbcf2333b033
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 8853445267
noncomputable def c2399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce33380f20cc8f320fc803100c800c00003000c30c32
noncomputable def c2399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f3fcfff33c3ff3333cfc333f38c333ccfcf3
noncomputable def c2399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2399tl c2399tr
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2399t⟩
theorem c2399tl_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tl.values = true := by
  decide +kernel
theorem c2399tr_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399tr.values = true := by
  decide +kernel
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2399tl c2399tr (by decide +kernel) c2399tl_closed c2399tr_closed
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 11413445267
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0038ccef0ccc32000030c00c40f2
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 12693445267
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c033f0cc00f30c80f2000030c00c4cce
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 16533445267
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffccef0cf0f2f0c80f2333bc3100c70313c300000c3330cfc30c32
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 17813445267
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff33bc33c3cbc3203c8ccec0c7f0c00c730c000030c3c30c32
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 19093445267
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcccef0ccc32000030c00c40f2
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 21653445267
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00e333bc3300c4c32000030c03300f2
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 24213445267
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33380f20fc80ce00c4c3200003000c30f32
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffcf33f3bc33fccfff3
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 25493445267
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3f330fccff33380f20fc8031000030c30cbc33
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 2453445287
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c80f2f0c703130c4c32fc3330c3c3300c00030000c30031
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f0f3f0cc0f3303cccef338ff20fcb3f2ffc8033
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 6293445287
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233c80f2c3cbcf2c0c7f0c00c730c000030c3c30c32
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc3cf00ff03f033f0cfcceffc8cce00cc0f3
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 8853445287
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf333bc3303ccc32000030c00c43f2
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 11413445287
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33383f20c38c32000030c00c4f32
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333fcf3f0cff3303cc3f3
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 12693445287
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0cc3f23338fce30c8f32000030c00c40f2
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccfffcc00f03cfcf30fccc0f
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 17813445287
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f230cbc3233c8f0cfc33c0c0000c0c0c30031
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f3c3cfc3ff33b033ffcbc0e333bc33
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 19093445287
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c320fcbf0c000030c3c30031
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc0f3333bccef0cf0f3
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 24213445287
noncomputable def c2415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3cc83f2333803100003000c30c32
noncomputable def c2415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333ffcf3f0cff3303cc3f3
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2415t⟩
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  decide +kernel
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 25493445287
noncomputable def c2416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff03cc3f333fc3f23338031000030c30cbc33
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2416t⟩
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  decide +kernel
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 1173445327
noncomputable def c2417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccfcef0cff3330c8f32000030c00c4cce
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2417t⟩
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  decide +kernel
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 1173445347
noncomputable def c2418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccfcef0cff3330c8f32000030c00c4cce
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2418t⟩
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  decide +kernel
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 1173445367
noncomputable def c2419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333f38c333ccc0ce30c8f3200c40000c0030c00c8cce
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2419t⟩
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  decide +kernel
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 2453445387
noncomputable def c2420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3300c0c3330ccc030c000030000c033c0
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f32f0c4f31cf3003130c7f31
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2420tll c2420tlr
noncomputable def c2420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cffce00ccc33333bccef3cbff20338fce
noncomputable def c2420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0ffccfcf3ffcfc0f
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2420t⟩
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tll.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tlr.values = true := by
  decide +kernel
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420trl.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420trr.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 6293445387
noncomputable def c2421tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3a60dbd201ee04cef4a97b8009bd2bd2e0026f48f7b8009bd2bdee0026f48002800058a000a00260b8000000228100000000400000013071400010724e0af7a0009bd2
noncomputable def c2421tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf7a00099c33dee002693c07b8130a37bdee000289c003a60ea2701e804c1aeef7a0000a27bd2e000289ef7a0000483bd28000120e97a00004830000983920e97b8000a27
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26098380048000), (unpackWindows 9 3 5 0x5ef7a5ee7bdef4b80f7bde8001c0028000), c2421t⟩
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tl.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421tr.values = true := by
  decide +kernel
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 2) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 8853445387
noncomputable def c2422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3fff3303ff3300cfc33f3cccce3cc80f200c4000003030c30c8fce
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2422t⟩
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  decide +kernel
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 11413445387
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3fff3303ff3300cfc33f3cccce03c800e30c80000c300313cc8fce
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 12693445387
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303fcf3f0cff33ffccfce03c8cce30c80000c300313cc8033
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 16533445387
noncomputable def c2425tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058a9d4a0026079b3b81306b99d4a0000e0800041c93826cea0000a0400000022810000000040000001307146cea04c1c5007a81306b9
noncomputable def c2425tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb66983af5eed98000aa7000e983aa9ead9a60ebd70156000120c000260e4833d5a002670a77680099c2a94e000120ead98000aa7
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671127598) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26098380048000), (unpackWindows 11 3 5 0xd9ddb3a80f5bb6756ce7769ead000f3a940028000), c2425t⟩
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tl.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tr.values = true := by
  decide +kernel
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671127598) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 17813445387
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3bff2f0380f23ccbf32f3c8c32fc300310c300003033c0c3c33c32
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fc03f30fcf3ff3cfc33fccffcef338fce00cfff3
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 19093445387
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc033f0cfcf33338f3203c8031000030c30c8fce
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 21653445387
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f3203c8031000030c0330c32
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff3300cfc330ccfcf3
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 24213445387
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338f3203c803100003000c30c32
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff333f38033f0cfcf3
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 25493445387
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f23338fce30c8f32000030c00c40f2
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ffffccc3ffccfcf30fccf3f
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 1173461427
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef0ccc32003430d303833c00c4cc00000c0000f00f1
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 1173493427
noncomputable def c2432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf3330c80310c34fc00000cc00cf0f32
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2432t⟩
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 1) c2432t.values = true := by
  decide +kernel
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 1173501427
noncomputable def c2433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cccce3f3bf3330c80310c34fc00000cc00cf0f32
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2433t⟩
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  decide +kernel
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 1173509427
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c430d00c8fc00000300330033c
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc330338cce3f3bc33
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 1173533427
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233380310000cc00cf033d
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 1173541427
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4cf13cf3f3c00c4c3cf0f0cc00003c00f30033c
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0cfc32f038cce3cf7f3d30f7c3d0cf4c32
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 1173557427
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c433d30c8fc00000300330033c
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff330f38fcef0cccf3
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 1173581427
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf433c00c40f13300fc00000c003c0003c
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33c38cce30c8f323038fce
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 1173445447
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccccef33bc32f3c4c32f03bc31fcf00310cf000030f3c3c3cf0cf1
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 2453445467
noncomputable def c2440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fccef0cfcf2f0c8cf2333bc3100c4c313cf0000c00033cfcf0c32
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2440t⟩
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  decide +kernel
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 3733445467
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f3338cf2f3cbccec0c7f3c00c733c000033c3cf0c32
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 6293445467
noncomputable def c2442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fccef3c8ccec0cc03130c8f3c000033cfcf0cf2
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2442t⟩
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  decide +kernel
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 8853445467
noncomputable def c2443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff33bc33f3cbc3233c8cce00c4f3cfcf3c3c0000c3c0cf0c32
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2443t⟩
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  decide +kernel
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 11413445467
noncomputable def c2444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc0e333bc3300c4c32000003c0cf0cf2
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2444t⟩
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  decide +kernel
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 12693445467
noncomputable def c2445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cfc33003c0f233c8031000033c30c8cce
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2445t⟩
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  decide +kernel
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 16533445467
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3338cf2f3cbcce30c8031f0c4f3c000033cfcf3c32
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 17813445467
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccce33cbcf2f33803130c8f3c000033cfcf3c32
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 19093445467
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff3c8ccef33803130c8f3c000033cfcf0cf2
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 21653445467
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fcf0cfcf3f033c0000c3cf0f0f3c
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffccef0cfc0ef0c8cf2f3c8cce
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 24213445467
noncomputable def c2450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef0ccc32000033c00c4cf2
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2450t⟩
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  decide +kernel
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 25493445467
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fccce0fc8ff230c80000cf003133cbc33
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 1173445487
noncomputable def c2452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fcccfcef0cccf33338c323cc833c000030000c43ce
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2452t⟩
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  decide +kernel
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 6293445527
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacaa001eb2a55a8007aca000a001dc9805480f1aaa4d64001eb2800039a2281000a000122800000ee694000000004000001dcd10000000008a040029dcd48a
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9500078bb2a6a001e51e55a800091fad6a000247c05480ee537ad640000e0d359000091f01520000e0eb29000038395640000e0eb2a800091f
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230939850) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1dc77340038000), (unpackWindows 8 3 5 0xad6b2ad6b2a95354d6402a40028000), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 2) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230939850) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 8853445527
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80fc00c433130f033c00000c00f00f3c
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ff0cff333fc8cce3f3bcf3
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 11413445527
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c323cc8cf20cf003100000c000f0331
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf33338fcef0cfff3
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 12693445527
noncomputable def c2456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce03c8cf23fc833130c833c00000c000c4f32
noncomputable def c2456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2456t⟩
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tl.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456tr.values = true := by
  decide +kernel
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 17813445527
noncomputable def c2457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00000c00f03c3c
noncomputable def c2457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320cc4c32f0cbffcf3f03fc3ff0031
noncomputable def c2457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2457tll c2457tlr
noncomputable def c2457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcefc38ccef33bff233cbcf23fcbc0e
noncomputable def c2457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c2457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2457trl c2457trr
noncomputable def c2457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2457tl c2457tr
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457tll_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tll.values = true := by
  decide +kernel
theorem c2457tlr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tlr.values = true := by
  decide +kernel
theorem c2457tl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2457tll c2457tlr (by decide +kernel) c2457tll_closed c2457tlr_closed
theorem c2457trl_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457trl.values = true := by
  decide +kernel
theorem c2457trr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457trr.values = true := by
  decide +kernel
theorem c2457tr_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2457trl c2457trr (by decide +kernel) c2457trl_closed c2457trr_closed
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2457tl c2457tr (by decide +kernel) c2457tl_closed c2457tr_closed
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 19093445527
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3200c43313ff3cfc0ff3ffc03f0f3cfcf03c000000c00cf0cfc
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3ff0ccfceff38cce33c8ff2f33bf33
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 21653445527
noncomputable def c2459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8ffc00c43310cf0cfc00000c00f003fc
noncomputable def c2459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3ff0cff333fc8cce3f3bcf3
noncomputable def c2459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2459tl c2459tr
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2459t⟩
theorem c2459tl_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tl.values = true := by
  decide +kernel
theorem c2459tr_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459tr.values = true := by
  decide +kernel
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2459tl c2459tr (by decide +kernel) c2459tl_closed c2459tr_closed
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 24213445527
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c803100000c00cf0331
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf33f3bc33fccfff3
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 25493445527
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce33c83f23fc833130c833c00000c000c4f32
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 1173445547
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f38f0e333bc333cc80f130c833c000003c00c4c0e
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 2453445567
noncomputable def c2463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf303c0cf333ccc030c000030000c033c0
noncomputable def c2463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbf3130cbc3230c7c31c3f33fc00c4f31
noncomputable def c2463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2463tll c2463tlr
noncomputable def c2463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff38ccef338fce3fcbff203c8cf2f3c80ce
noncomputable def c2463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0ffccfcf3ffcfc0f
noncomputable def c2463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2463trl c2463trr
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2463t⟩
theorem c2463tll_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tll.values = true := by
  decide +kernel
theorem c2463tlr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tlr.values = true := by
  decide +kernel
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2463tll c2463tlr (by decide +kernel) c2463tll_closed c2463tlr_closed
theorem c2463trl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trl.values = true := by
  decide +kernel
theorem c2463trr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trr.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2463trl c2463trr (by decide +kernel) c2463trl_closed c2463trr_closed
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 3733445567
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f20c3cb30f20c0c8c0f1f03c73032000c4c33cf0cf3c03c00000c03c00cf3c031
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30ffc03cf0333c03c330f0c33bfcf2cc03b3cf2033c83cf23f3cb30ce
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 2) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 6293445567
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc833f2ccfc8fcf2fc3c80cf2ff3cb30f2f03c830f2000c4000000cf3c33c0c0c8f0f2
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33ff30f3c33ff00fcc03cf00f0cc3fc0f33c0ccc0f3300cc30cecc33b0033f00cfc00f
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 8853445567
noncomputable def c2466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffcccfcef0cfcf303c8c323cc833c000003c00c4cce
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2466t⟩
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  decide +kernel
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 11413445567
noncomputable def c2467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffcccfcef0cfcf30038f3203c8031000033c30c8cce
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2467t⟩
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  decide +kernel
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 12693445567
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303fcf3f0cff33ffccfce03c8cce30c80000cf00313cc8033
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 16533445567
noncomputable def c2469t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0330ccfc0cf2fc03830ce000c4f0f100000f03c00cf03032
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2469t⟩
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 2) c2469t.values = true := by
  decide +kernel
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 17813445567
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03bcf2ffcbf32f0c8f3203c80313cf3f3cf0f00000c00c3c0cf0c32
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0ffff330fcf3ffccffcef0cfcce0338cce3f3bcf3
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 19093445567
noncomputable def c2471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff33338f3203c8031000033c30c8fce
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2471t⟩
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  decide +kernel
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 21653445567
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230c8f3203c83fc000033c03f0031
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffcf33f3bc33fccfff3
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 24213445567
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff333f3bc33f3cc0ce3cc80f200c40000c0033c30c8cce
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 25493445567
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f23338fce30c8f32000033c00c40f2
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3ff3cc3f3ffccf3f
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 2453445587
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf320fcb3fc00c4c320cf333c0000300c0f30fc
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf33fcfff3fccc0f30f38fcef0cccf3
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 6293445587
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5ee0026f4af7b8009bd2a5e80026f48f4b8009bd2bd2e0026f48002800058a000a00260b80000002281000000004000000130794000107a4e0807a0133bb2
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d18002670cf4b8009a4fbdee000289c003a60fa2701e804c18fe97a0000a27bd2e000289ef7a0000483bd28000120e97a00004830000983d20e97b8000a27
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x260983c0048000), (unpackWindows 9 3 5 0x5ef7a5ef7a5cf4bd2f401e8001c0028000), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 8853445587
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfffccccf03cfc33fccfcf33338f320fc8031000033c30c8fce
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 11413445587
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333c0f3f0cff33f3cccce0fc830e30c80000cf00313cc8fce
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 12693445587
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f23338fce30c8f32000033c00c40f2
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccfffcc00ffccc0f3f3ccc0f
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 15253445587
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32fff003130cbf3c0003c3c0cf3cfc
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3cfff333fff333338fcef0cc0f3
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 17813445587
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf038f0e3cc83f23038f3c00c4c3c000003c0cf0c32
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cfff303ffc33fcccfce333bcceff380f3
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 19093445587
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef0cfcce0fc8cce3f3803130c8f3c000033cfcf0f32
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff303cfcf330fff3f
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 21653445587
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f320fc8031000033c0ff0c32
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333ffcf3f0cff3303cc3f3
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 24213445587
noncomputable def c2484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f320fc803100003000cf0c32
noncomputable def c2484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffff333fc0f33f3bc33fccfcf3
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2484t⟩
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tl.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484tr.values = true := by
  decide +kernel
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 1) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 25493445587
noncomputable def c2485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383f23338c32000033c00c4f32
noncomputable def c2485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f3fccc0f3f3cfff3
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2485t⟩
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tl.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485tr.values = true := by
  decide +kernel
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 1) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 2456653207
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31c30003100030000300c31
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cccef33bc33f0c8cf23c37f0d30cbcf2
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 1) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 3736653207
noncomputable def c2487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc373313cc7f3100c703100000c0c300331
noncomputable def c2487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f333bccef0cccf23c37f0d30cbcf2
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  decide +kernel
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 15256653207
noncomputable def c2488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc4c0df0c43313cc70c000c7c0000030000300c31
noncomputable def c2488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcf2333bcce30cbc320c34f0dfc34cf2
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2488t⟩
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  decide +kernel
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 16536653207
noncomputable def c2489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0cc4f31fcc403100000c0c303c31
noncomputable def c2489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cccf2fc34c32f0cbcf2
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2489t⟩
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tl.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489tr.values = true := by
  decide +kernel
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 1) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 1176661207
noncomputable def c2490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8c0e333800d000003103c430d
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2490t⟩
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  decide +kernel
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 2456669207
noncomputable def c2491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0df0c430dcc37031000300000c4c31
noncomputable def c2491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fccef0cf0f230cbc3203c8cce
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2491t⟩
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  decide +kernel
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 15256669207
noncomputable def c2492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c37f0d0c34c0df03730d3cc4331ccc40310003c00c0c7f31
noncomputable def c2492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc33333bccef0cfcf2033b0f230c80f233cb0ce
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2492t⟩
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  decide +kernel
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
noncomputable def c2493M : Machine 4 := unpackMachine4 1176693207
noncomputable def c2493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccfcef0cff3330c8f3200000310c34cce
noncomputable def c2493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2493t⟩
theorem c2493t_closed : every (GhostNGram.checkLocal c2493M c2493S 1) c2493t.values = true := by
  decide +kernel
noncomputable def c2493 : VerifiedNonhalting4 := ⟨c2493M,
  GhostNGram.check_neverHalts c2493M c2493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2493t_closed)⟩
noncomputable def c2494M : Machine 4 := unpackMachine4 1176701207
noncomputable def c2494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccfcef0cff3330c8f3200000310c34cce
noncomputable def c2494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2494t⟩
theorem c2494t_closed : every (GhostNGram.checkLocal c2494M c2494S 1) c2494t.values = true := by
  decide +kernel
noncomputable def c2494 : VerifiedNonhalting4 := ⟨c2494M,
  GhostNGram.check_neverHalts c2494M c2494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2494t_closed)⟩
noncomputable def c2495M : Machine 4 := unpackMachine4 2456709207
noncomputable def c2495tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcaec983e500b5b260f9402d6cc8325032bb3e0c9402d6cf8325032bb260c9402d6c98325032bb0009940000000004032bb00001002d6c00265032bb320c940
noncomputable def c2495tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17958132cd9ae5604cb36400041906155e56000b366b958002cd900000008a0400041f02812d6cc83e5032bb3e0f9402d6cf83e5000000130615
noncomputable def c2495tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486223759680) c2495tlll c2495tllr
noncomputable def c2495tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16b0641995795c1f0665ae5604c1995795c190665ae570641996b95c1f2cd9016b07cb36405ac192cd95e57064b366b95c192cd95e5707cb3657958130665
noncomputable def c2495tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32bca60c82e2d7298320b8000320f81e000a00260bb2bc800982e000a000162b2bc800058a016b07c1994000260c3820000c830e08000260f81e
noncomputable def c2495tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2995137742437) c2495tlrl c2495tlrr
noncomputable def c2495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24294665433) c2495tll c2495tlr
noncomputable def c2495trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac83eb08002be0fac2caf2f83e0b8b5cbe0f82e000a983eb08b5ca60f82ecaf2c83e0b8b5cbe0c82e2d72c8320bb2bcbe0c82ecaf2983e0b8b5cb20f82e
noncomputable def c2495trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32bcb20f5ca2d72c83d728b5cbe0c5cacaf2983d728b5ca60f5cacaf2c831728b5cb20c5ca2d72002572b2bca60c5ca2d72983172b2bcbe0c5ca
noncomputable def c2495trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486573958602) c2495trll c2495trlr
noncomputable def c2495trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf0641ecd795c1907b3000e04c1ecd79581307b3ae5604c1ecd79580004835e560002c9c002be0c8562d72f83d728002b20c8560156000120eb958000b27
noncomputable def c2495trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b95c1f0b3f016b07c2cfeb95c190b3f016b0642cfd795c1f0b3fae5604c2cfc05a8130b3f5e5707c1eceb95c1f07b35e5604c2cfd795c190b3f
noncomputable def c2495trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2995137349555) c2495trrl c2495trrr
noncomputable def c2495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486638994890) c2495trl c2495trr
noncomputable def c2495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486626400302) c2495tl c2495tr
noncomputable def c2495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x107c20c801307c1ec83d307be0c641898300048000), (unpackWindows 7 3 5 0x5ae72bc80b5ae56bcac0028000), c2495t⟩
theorem c2495tlll_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlll.values = true := by
  decide +kernel
theorem c2495tllr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tllr.values = true := by
  decide +kernel
theorem c2495tll_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486223759680) c2495tlll c2495tllr (by decide +kernel) c2495tlll_closed c2495tllr_closed
theorem c2495tlrl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlrl.values = true := by
  decide +kernel
theorem c2495tlrr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlrr.values = true := by
  decide +kernel
theorem c2495tlr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2995137742437) c2495tlrl c2495tlrr (by decide +kernel) c2495tlrl_closed c2495tlrr_closed
theorem c2495tl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24294665433) c2495tll c2495tlr (by decide +kernel) c2495tll_closed c2495tlr_closed
theorem c2495trll_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trll.values = true := by
  decide +kernel
theorem c2495trlr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trlr.values = true := by
  decide +kernel
theorem c2495trl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486573958602) c2495trll c2495trlr (by decide +kernel) c2495trll_closed c2495trlr_closed
theorem c2495trrl_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trrl.values = true := by
  decide +kernel
theorem c2495trrr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trrr.values = true := by
  decide +kernel
theorem c2495trr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2995137349555) c2495trrl c2495trrr (by decide +kernel) c2495trrl_closed c2495trrr_closed
theorem c2495tr_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486638994890) c2495trl c2495trr (by decide +kernel) c2495trl_closed c2495trr_closed
theorem c2495t_closed : every (GhostNGram.checkLocal c2495M c2495S 2) c2495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486626400302) c2495tl c2495tr (by decide +kernel) c2495tl_closed c2495tr_closed
noncomputable def c2495 : VerifiedNonhalting4 := ⟨c2495M,
  GhostNGram.check_neverHalts c2495M c2495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2495t_closed)⟩
noncomputable def c2496M : Machine 4 := unpackMachine4 15256709207
noncomputable def c2496tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc7fcc0000c7f30000003f000ff003f0c0
noncomputable def c2496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c83032030c8f30d3c034fc0d00c340032
noncomputable def c2496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c2496tll c2496tlr
noncomputable def c2496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfcf03f3f0fc33330f0ccfc333cccc3033033383cce003383cf20c0383c0e0c338f033
noncomputable def c2496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2496tl c2496tr
noncomputable def c2496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2496t⟩
theorem c2496tll_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tll.values = true := by
  decide +kernel
theorem c2496tlr_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tlr.values = true := by
  decide +kernel
theorem c2496tl_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c2496tll c2496tlr (by decide +kernel) c2496tll_closed c2496tlr_closed
theorem c2496tr_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496tr.values = true := by
  decide +kernel
theorem c2496t_closed : every (GhostNGram.checkLocal c2496M c2496S 2) c2496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2496tl c2496tr (by decide +kernel) c2496tl_closed c2496tr_closed
noncomputable def c2496 : VerifiedNonhalting4 := ⟨c2496M,
  GhostNGram.check_neverHalts c2496M c2496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2496t_closed)⟩
noncomputable def c2497M : Machine 4 := unpackMachine4 2456717207
noncomputable def c2497tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d0cc340c31000c430310f0c4c30003c00cc0000000c00000c00cf00
noncomputable def c2497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338f0ce0fcc8ff32003c8fc320ccc8f0320fc3430320f0c8f332
noncomputable def c2497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2497tll c2497tlr
noncomputable def c2497trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff333030ccfc33ff0ccffce3c0ccf3ce3f33833ce0ff3bf033
noncomputable def c2497trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c3c0f3ffcffff30c03ffcf33cfcff0f3ffcccf0f33f3cff3f3
noncomputable def c2497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c2497trl c2497trr
noncomputable def c2497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2497tl c2497tr
noncomputable def c2497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2497t⟩
theorem c2497tll_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tll.values = true := by
  decide +kernel
theorem c2497tlr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tlr.values = true := by
  decide +kernel
theorem c2497tl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2497tll c2497tlr (by decide +kernel) c2497tll_closed c2497tlr_closed
theorem c2497trl_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trl.values = true := by
  decide +kernel
theorem c2497trr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497trr.values = true := by
  decide +kernel
theorem c2497tr_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c2497trl c2497trr (by decide +kernel) c2497trl_closed c2497trr_closed
theorem c2497t_closed : every (GhostNGram.checkLocal c2497M c2497S 2) c2497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2497tl c2497tr (by decide +kernel) c2497tl_closed c2497tr_closed
noncomputable def c2497 : VerifiedNonhalting4 := ⟨c2497M,
  GhostNGram.check_neverHalts c2497M c2497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2497t_closed)⟩
noncomputable def c2498M : Machine 4 := unpackMachine4 15256717207
noncomputable def c2498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d00c400d3037f00f303c000000c003c03fc0
noncomputable def c2498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff3cfff300fc033f0cccce3cc80f23f3bf33
noncomputable def c2498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2498tl c2498tr
noncomputable def c2498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2498t⟩
theorem c2498tl_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tl.values = true := by
  decide +kernel
theorem c2498tr_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498tr.values = true := by
  decide +kernel
theorem c2498t_closed : every (GhostNGram.checkLocal c2498M c2498S 1) c2498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2498tl c2498tr (by decide +kernel) c2498tl_closed c2498tr_closed
noncomputable def c2498 : VerifiedNonhalting4 := ⟨c2498M,
  GhostNGram.check_neverHalts c2498M c2498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2498t_closed)⟩
noncomputable def c2499M : Machine 4 := unpackMachine4 1176733207
noncomputable def c2499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cce00c4000330033d
noncomputable def c2499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2499t⟩
theorem c2499t_closed : every (GhostNGram.checkLocal c2499M c2499S 1) c2499t.values = true := by
  decide +kernel
noncomputable def c2499 : VerifiedNonhalting4 := ⟨c2499M,
  GhostNGram.check_neverHalts c2499M c2499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2499t_closed)⟩
noncomputable def c2500M : Machine 4 := unpackMachine4 1176741207
noncomputable def c2500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccccef33bc32fcf4c32f03833d30f7c3d33c400000c7c31f3c4f3d
noncomputable def c2500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2500t⟩
theorem c2500t_closed : every (GhostNGram.checkLocal c2500M c2500S 1) c2500t.values = true := by
  decide +kernel
noncomputable def c2500 : VerifiedNonhalting4 := ⟨c2500M,
  GhostNGram.check_neverHalts c2500M c2500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2500t_closed)⟩
noncomputable def c2501M : Machine 4 := unpackMachine4 2456749207
noncomputable def c2501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fccef0cfcf2f0c8cf2333bf3d0cf4f3d30c4000c000031f0c4c32
noncomputable def c2501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2501t⟩
theorem c2501t_closed : every (GhostNGram.checkLocal c2501M c2501S 1) c2501t.values = true := by
  decide +kernel
noncomputable def c2501 : VerifiedNonhalting4 := ⟨c2501M,
  GhostNGram.check_neverHalts c2501M c2501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2501t_closed)⟩
noncomputable def c2502M : Machine 4 := unpackMachine4 15256749207
noncomputable def c2502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffccef0cfcf2f0c8cf2333bf3d0cf4f3d30f4000f000031f0f4c32
noncomputable def c2502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2502t⟩
theorem c2502t_closed : every (GhostNGram.checkLocal c2502M c2502S 1) c2502t.values = true := by
  decide +kernel
noncomputable def c2502 : VerifiedNonhalting4 := ⟨c2502M,
  GhostNGram.check_neverHalts c2502M c2502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2502t_closed)⟩
noncomputable def c2503M : Machine 4 := unpackMachine4 5016773207
noncomputable def c2503tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058a000a983562a7798130bd174e80000e0af3a000038200010688a04000013069500000000400000260d10000000008a056e98130bd1
noncomputable def c2503tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15604c1cdc05580004835ba6000289e7798000a2774ee002670af3b80099c2bce80026078002800982e2adc002670a7438000483
noncomputable def c2503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2008434120734) c2503tl c2503tr
noncomputable def c2503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26098340048000), (unpackWindows 10 3 5 0x2f3bba77bce8e9d2779add32adc02ac0028000), c2503t⟩
theorem c2503tl_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tl.values = true := by
  decide +kernel
theorem c2503tr_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503tr.values = true := by
  decide +kernel
theorem c2503t_closed : every (GhostNGram.checkLocal c2503M c2503S 2) c2503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2008434120734) c2503tl c2503tr (by decide +kernel) c2503tl_closed c2503tr_closed
noncomputable def c2503 : VerifiedNonhalting4 := ⟨c2503M,
  GhostNGram.check_neverHalts c2503M c2503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2503t_closed)⟩
noncomputable def c2504M : Machine 4 := unpackMachine4 6296773207
noncomputable def c2504tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacaa001eb2a55a8007aca000a001dc9805480f1ab24d64001eb2800000ee595000a00012280000002281000000004000001dcb1000000e588a040029dcb48a
noncomputable def c2504tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9600078bb2a6a001e51e55a800091fad6a000247c05480ee62fad640000e0d359000091f01520000e0eb29000038395640000e0eb2a800091f
noncomputable def c2504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979230939850) c2504tl c2504tr
noncomputable def c2504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1dc772c0038000), (unpackWindows 8 3 5 0xad6b2ad6b2a95354d6402a40028000), c2504t⟩
theorem c2504tl_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tl.values = true := by
  decide +kernel
theorem c2504tr_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504tr.values = true := by
  decide +kernel
theorem c2504t_closed : every (GhostNGram.checkLocal c2504M c2504S 2) c2504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979230939850) c2504tl c2504tr (by decide +kernel) c2504tl_closed c2504tr_closed
noncomputable def c2504 : VerifiedNonhalting4 := ⟨c2504M,
  GhostNGram.check_neverHalts c2504M c2504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2504t_closed)⟩
noncomputable def c2505M : Machine 4 := unpackMachine4 11416773207
noncomputable def c2505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c323cc8cf20cc403d00000c000c433d
noncomputable def c2505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf33338fcef0cfff3
noncomputable def c2505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2505tl c2505tr
noncomputable def c2505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2505t⟩
theorem c2505tl_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tl.values = true := by
  decide +kernel
theorem c2505tr_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505tr.values = true := by
  decide +kernel
theorem c2505t_closed : every (GhostNGram.checkLocal c2505M c2505S 1) c2505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2505tl c2505tr (by decide +kernel) c2505tl_closed c2505tr_closed
noncomputable def c2505 : VerifiedNonhalting4 := ⟨c2505M,
  GhostNGram.check_neverHalts c2505M c2505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2505t_closed)⟩
noncomputable def c2506M : Machine 4 := unpackMachine4 12696773207
noncomputable def c2506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce03c8cf23fc833d30c803100000c00cc4f32
noncomputable def c2506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2506tl c2506tr
noncomputable def c2506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2506t⟩
theorem c2506tl_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tl.values = true := by
  decide +kernel
theorem c2506tr_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506tr.values = true := by
  decide +kernel
theorem c2506t_closed : every (GhostNGram.checkLocal c2506M c2506S 1) c2506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2506tl c2506tr (by decide +kernel) c2506tl_closed c2506tr_closed
noncomputable def c2506 : VerifiedNonhalting4 := ⟨c2506M,
  GhostNGram.check_neverHalts c2506M c2506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2506t_closed)⟩
noncomputable def c2507M : Machine 4 := unpackMachine4 24216773207
noncomputable def c2507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c833100000c000c433d
noncomputable def c2507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf33f3bc33fccfff3
noncomputable def c2507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2507tl c2507tr
noncomputable def c2507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2507t⟩
theorem c2507tl_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tl.values = true := by
  decide +kernel
theorem c2507tr_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507tr.values = true := by
  decide +kernel
theorem c2507t_closed : every (GhostNGram.checkLocal c2507M c2507S 1) c2507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2507tl c2507tr (by decide +kernel) c2507tl_closed c2507tr_closed
noncomputable def c2507 : VerifiedNonhalting4 := ⟨c2507M,
  GhostNGram.check_neverHalts c2507M c2507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2507t_closed)⟩
noncomputable def c2508M : Machine 4 := unpackMachine4 25496773207
noncomputable def c2508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce33c83f23fc833d30c803100000c00cc4f32
noncomputable def c2508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c2508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2508tl c2508tr
noncomputable def c2508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2508t⟩
theorem c2508tl_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tl.values = true := by
  decide +kernel
theorem c2508tr_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508tr.values = true := by
  decide +kernel
theorem c2508t_closed : every (GhostNGram.checkLocal c2508M c2508S 1) c2508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2508tl c2508tr (by decide +kernel) c2508tl_closed c2508tr_closed
noncomputable def c2508 : VerifiedNonhalting4 := ⟨c2508M,
  GhostNGram.check_neverHalts c2508M c2508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2508t_closed)⟩
noncomputable def c2509M : Machine 4 := unpackMachine4 1176781207
noncomputable def c2509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33f38f0e333bc333cc833d30c80f1000003100f4c0e
noncomputable def c2509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2509t⟩
theorem c2509t_closed : every (GhostNGram.checkLocal c2509M c2509S 1) c2509t.values = true := by
  decide +kernel
noncomputable def c2509 : VerifiedNonhalting4 := ⟨c2509M,
  GhostNGram.check_neverHalts c2509M c2509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2509t_closed)⟩
noncomputable def c2510M : Machine 4 := unpackMachine4 2456789207
noncomputable def c2510tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc400313c0c7f031f0300ccc000003c00030303ccc0
noncomputable def c2510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2fccf43032fc0c8333d3ccc7f33100cf4f33d
noncomputable def c2510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2510tll c2510tlr
noncomputable def c2510trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce0c338f0cefc338fcf2fc3c80cf20f3cbfcf2
noncomputable def c2510trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30ffc03c330f3cc3ff0333f33bfcce3c0ccf00f
noncomputable def c2510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2510trl c2510trr
noncomputable def c2510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2510tl c2510tr
noncomputable def c2510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2510t⟩
theorem c2510tll_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tll.values = true := by
  decide +kernel
theorem c2510tlr_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tlr.values = true := by
  decide +kernel
theorem c2510tl_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2510tll c2510tlr (by decide +kernel) c2510tll_closed c2510tlr_closed
theorem c2510trl_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510trl.values = true := by
  decide +kernel
theorem c2510trr_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510trr.values = true := by
  decide +kernel
theorem c2510tr_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2510trl c2510trr (by decide +kernel) c2510trl_closed c2510trr_closed
theorem c2510t_closed : every (GhostNGram.checkLocal c2510M c2510S 2) c2510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2510tl c2510tr (by decide +kernel) c2510tl_closed c2510tr_closed
noncomputable def c2510 : VerifiedNonhalting4 := ⟨c2510M,
  GhostNGram.check_neverHalts c2510M c2510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2510t_closed)⟩
noncomputable def c2511M : Machine 4 := unpackMachine4 15256789207
noncomputable def c2511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d0ccf4003100cc4f03dfc300fcc000003f0003c303fcc0
noncomputable def c2511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f3ccfc3cce3c0ccf03f0f3c830ce0c0c830f2033c80cce
noncomputable def c2511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2511tl c2511tr
noncomputable def c2511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2511t⟩
theorem c2511tl_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tl.values = true := by
  decide +kernel
theorem c2511tr_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511tr.values = true := by
  decide +kernel
theorem c2511t_closed : every (GhostNGram.checkLocal c2511M c2511S 2) c2511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2511tl c2511tr (by decide +kernel) c2511tl_closed c2511tr_closed
noncomputable def c2511 : VerifiedNonhalting4 := ⟨c2511M,
  GhostNGram.check_neverHalts c2511M c2511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2511t_closed)⟩
noncomputable def c2512M : Machine 4 := unpackMachine4 2463045207
noncomputable def c2512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31c30003100030000300c31
noncomputable def c2512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f333bccef0c8cf2f3cbc33
noncomputable def c2512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2512tl c2512tr
noncomputable def c2512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2512t⟩
theorem c2512tl_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tl.values = true := by
  decide +kernel
theorem c2512tr_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512tr.values = true := by
  decide +kernel
theorem c2512t_closed : every (GhostNGram.checkLocal c2512M c2512S 1) c2512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2512tl c2512tr (by decide +kernel) c2512tl_closed c2512tr_closed
noncomputable def c2512 : VerifiedNonhalting4 := ⟨c2512M,
  GhostNGram.check_neverHalts c2512M c2512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2512t_closed)⟩
noncomputable def c2513M : Machine 4 := unpackMachine4 3743045207
noncomputable def c2513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f333bc33003cc32000003103c4c0e
noncomputable def c2513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2513t⟩
theorem c2513t_closed : every (GhostNGram.checkLocal c2513M c2513S 1) c2513t.values = true := by
  decide +kernel
noncomputable def c2513 : VerifiedNonhalting4 := ⟨c2513M,
  GhostNGram.check_neverHalts c2513M c2513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2513t_closed)⟩
noncomputable def c2514M : Machine 4 := unpackMachine4 8863045207
noncomputable def c2514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf33cc8cce000003130c8fce
noncomputable def c2514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2514t⟩
theorem c2514t_closed : every (GhostNGram.checkLocal c2514M c2514S 1) c2514t.values = true := by
  decide +kernel
noncomputable def c2514 : VerifiedNonhalting4 := ⟨c2514M,
  GhostNGram.check_neverHalts c2514M c2514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2514t_closed)⟩
noncomputable def c2515M : Machine 4 := unpackMachine4 10143045207
noncomputable def c2515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf33cc8cce000003130c8fce
noncomputable def c2515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2515t⟩
theorem c2515t_closed : every (GhostNGram.checkLocal c2515M c2515S 1) c2515t.values = true := by
  decide +kernel
noncomputable def c2515 : VerifiedNonhalting4 := ⟨c2515M,
  GhostNGram.check_neverHalts c2515M c2515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2515t_closed)⟩
noncomputable def c2516M : Machine 4 := unpackMachine4 15263053207
noncomputable def c2516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc4c0d0cc4c31f0c4f31f3030c03303c0000030000300031
noncomputable def c2516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffccef0cc33ff3cbc3233cbf0d0c34f0d30c8cce
noncomputable def c2516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2516tl c2516tr
noncomputable def c2516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2516t⟩
theorem c2516tl_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tl.values = true := by
  decide +kernel
theorem c2516tr_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516tr.values = true := by
  decide +kernel
theorem c2516t_closed : every (GhostNGram.checkLocal c2516M c2516S 1) c2516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2516tl c2516tr (by decide +kernel) c2516tl_closed c2516tr_closed
noncomputable def c2516 : VerifiedNonhalting4 := ⟨c2516M,
  GhostNGram.check_neverHalts c2516M c2516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2516t_closed)⟩
noncomputable def c2517M : Machine 4 := unpackMachine4 15263061207
noncomputable def c2517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccce30c8c0ef0cc0f10034cc00000c0000c430d
noncomputable def c2517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2517t⟩
theorem c2517t_closed : every (GhostNGram.checkLocal c2517M c2517S 1) c2517t.values = true := by
  decide +kernel
noncomputable def c2517 : VerifiedNonhalting4 := ⟨c2517M,
  GhostNGram.check_neverHalts c2517M c2517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2517t_closed)⟩
noncomputable def c2518M : Machine 4 := unpackMachine4 15263069207
noncomputable def c2518tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf303f0c00f30330c000000f0000c300f0c0
noncomputable def c2518tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c34030dc0c34300dff3000031c00c7300d
noncomputable def c2518tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c2518tlll c2518tllr
noncomputable def c2518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3cbccf20f3cb0cf2f03c80cf2333cb00f20c0c800f2fcc34330dccc34f30d300c8c0f2
noncomputable def c2518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c2518tll c2518tlr
noncomputable def c2518trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf30333c0ccfcce0f33b3cceff338ccce0333b0cce0c33bfcf23033bc0cecc33bccce
noncomputable def c2518trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccff333f3ccffc33fc0cfcc33f0ccff303ffcccc303fcccccc333f0ccc33333cccc033f
noncomputable def c2518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197427) c2518trl c2518trr
noncomputable def c2518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2518tl c2518tr
noncomputable def c2518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2518t⟩
theorem c2518tlll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlll.values = true := by
  decide +kernel
theorem c2518tllr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tllr.values = true := by
  decide +kernel
theorem c2518tll_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c2518tlll c2518tllr (by decide +kernel) c2518tlll_closed c2518tllr_closed
theorem c2518tlr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tlr.values = true := by
  decide +kernel
theorem c2518tl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c2518tll c2518tlr (by decide +kernel) c2518tll_closed c2518tlr_closed
theorem c2518trl_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trl.values = true := by
  decide +kernel
theorem c2518trr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518trr.values = true := by
  decide +kernel
theorem c2518tr_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197427) c2518trl c2518trr (by decide +kernel) c2518trl_closed c2518trr_closed
theorem c2518t_closed : every (GhostNGram.checkLocal c2518M c2518S 2) c2518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2518tl c2518tr (by decide +kernel) c2518tl_closed c2518tr_closed
noncomputable def c2518 : VerifiedNonhalting4 := ⟨c2518M,
  GhostNGram.check_neverHalts c2518M c2518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2518t_closed)⟩
noncomputable def c2519M : Machine 4 := unpackMachine4 15263093207
noncomputable def c2519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffcccfcef0cfcf33cc830d30c8fc00000cc000c4cce
noncomputable def c2519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2519t⟩
theorem c2519t_closed : every (GhostNGram.checkLocal c2519M c2519S 1) c2519t.values = true := by
  decide +kernel
noncomputable def c2519 : VerifiedNonhalting4 := ⟨c2519M,
  GhostNGram.check_neverHalts c2519M c2519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2519t_closed)⟩
noncomputable def c2520M : Machine 4 := unpackMachine4 15263101207
noncomputable def c2520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffcccfcef0cfcf33cc830d30c8fc00000cc000c4cce
noncomputable def c2520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2520t⟩
theorem c2520t_closed : every (GhostNGram.checkLocal c2520M c2520S 1) c2520t.values = true := by
  decide +kernel
noncomputable def c2520 : VerifiedNonhalting4 := ⟨c2520M,
  GhostNGram.check_neverHalts c2520M c2520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2520t_closed)⟩
noncomputable def c2521M : Machine 4 := unpackMachine4 15263109207
noncomputable def c2521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf230c8f323c34c0d0c34032ff03cc03f03f000003c003300031
noncomputable def c2521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3fffcff33f3ccc3f0cccc33f0ccfce0338cce00ccf33
noncomputable def c2521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2521tl c2521tr
noncomputable def c2521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2521t⟩
theorem c2521tl_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tl.values = true := by
  decide +kernel
theorem c2521tr_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521tr.values = true := by
  decide +kernel
theorem c2521t_closed : every (GhostNGram.checkLocal c2521M c2521S 1) c2521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2521tl c2521tr (by decide +kernel) c2521tl_closed c2521tr_closed
noncomputable def c2521 : VerifiedNonhalting4 := ⟨c2521M,
  GhostNGram.check_neverHalts c2521M c2521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2521t_closed)⟩
noncomputable def c2522M : Machine 4 := unpackMachine4 15263117207
noncomputable def c2522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc34f0d0037fc000c4c0df303f003303c000000c003c00fc0
noncomputable def c2522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03ff3cfff330fc033f0cccce3cc80f23f3bf33
noncomputable def c2522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2522tl c2522tr
noncomputable def c2522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2522t⟩
theorem c2522tl_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tl.values = true := by
  decide +kernel
theorem c2522tr_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522tr.values = true := by
  decide +kernel
theorem c2522t_closed : every (GhostNGram.checkLocal c2522M c2522S 1) c2522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2522tl c2522tr (by decide +kernel) c2522tl_closed c2522tr_closed
noncomputable def c2522 : VerifiedNonhalting4 := ⟨c2522M,
  GhostNGram.check_neverHalts c2522M c2522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2522t_closed)⟩
noncomputable def c2523M : Machine 4 := unpackMachine4 15263133207
noncomputable def c2523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcccef0cc33d0000cc000c4c32
noncomputable def c2523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2523t⟩
theorem c2523t_closed : every (GhostNGram.checkLocal c2523M c2523S 1) c2523t.values = true := by
  decide +kernel
noncomputable def c2523 : VerifiedNonhalting4 := ⟨c2523M,
  GhostNGram.check_neverHalts c2523M c2523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2523t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
