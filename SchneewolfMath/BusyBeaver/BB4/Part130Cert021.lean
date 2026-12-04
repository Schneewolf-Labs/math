import SchneewolfMath.BusyBeaver.BB4Partition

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
