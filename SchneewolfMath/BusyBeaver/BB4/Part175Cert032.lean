import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c2364M : Machine 4 := unpackMachine4 23077837237
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9356000da8400000032810000f38ca0572c00038d0936e01d30f2edb8074c3c6df0000e3400558e8f91c93560001032ed5800040c5b56000060000000001806ad0000060005580001800001479c600ab90074c3c
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb5601d1edc0000074797935601d1edd72680035c65c9a3a3eeb9b768e8fbae6dda000d719ab6800058e00003a3ce08002800058e936e01c5b840028003a2d6ada000e8b4ab900716e1bb6e01c5b84002d1e758e
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3218406913697) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x741d1f479c0018000), (unpackWindows 11 3 5 0x176de4db95726ddab935ab6ddab935602ac0028000), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3218406913697) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 23077837297
noncomputable def c2365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc3f33033cc3cf300ff0000c0f03000fc0f0cc
noncomputable def c2365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f2033c8fcf20cfc830cd3ff3000f103fc4f0f2
noncomputable def c2365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2365tll c2365tlr
noncomputable def c2365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fff00fc033ff0cfc33fe0ffc8fff20c0f83ffe
noncomputable def c2365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff333ffccff00fffc3ff
noncomputable def c2365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c2365trl c2365trr
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2365t⟩
theorem c2365tll_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tll.values = true := by
  decide +kernel
theorem c2365tlr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tlr.values = true := by
  decide +kernel
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2365tll c2365tlr (by decide +kernel) c2365tll_closed c2365tlr_closed
theorem c2365trl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trl.values = true := by
  decide +kernel
theorem c2365trr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trr.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c2365trl c2365trr (by decide +kernel) c2365trl_closed c2365trr_closed
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 23077837337
noncomputable def c2366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cf3c03f000c3c30fcc3ff0
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0cfcc3e3cf8cfe3334fcdff300f10fc40f2
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2366t⟩
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 23077837357
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf3e33f8ffe3f340f23034f0d3334c3e
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 23077837377
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff80f20fc4ccd3f34c3e
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 23077837397
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc03c7f0cf030f0cf3303f0ffc3f3000c3c30f3c0c0c
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3ff803f30fcf3e03f80f23334fcd30f8cfe
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 23077837437
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1f3f0f3cfcf3ffc30f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcffe33fbcfe0cfcc3e3cfbfcdf334fcd03c80fe
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 23077837457
noncomputable def c2371tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c33f0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c2371tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0dfcc40f13ff3ffcf0c7cf1
noncomputable def c2371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2371tll c2371tlr
noncomputable def c2371trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cfbcf2ffc8c3ef0cbf32f334fcdff340f2
noncomputable def c2371trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f3ffbffe03f8cfef3f8c3f
noncomputable def c2371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2371trl c2371trr
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2371t⟩
theorem c2371tll_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tll.values = true := by
  decide +kernel
theorem c2371tlr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tlr.values = true := by
  decide +kernel
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2371tll c2371tlr (by decide +kernel) c2371tll_closed c2371tlr_closed
theorem c2371trl_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371trl.values = true := by
  decide +kernel
theorem c2371trr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371trr.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2371trl c2371trr (by decide +kernel) c2371trl_closed c2371trr_closed
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 23077837477
noncomputable def c2372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3cf000c3c30fcc03f0
noncomputable def c2372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343f13337ffc33f3cfc3ff00f1
noncomputable def c2372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2372tll c2372tlr
noncomputable def c2372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0f80f2ff37c32fccbcf2
noncomputable def c2372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe03f8cfef3fbffe
noncomputable def c2372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2372trl c2372trr
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2372t⟩
theorem c2372tll_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tll.values = true := by
  decide +kernel
theorem c2372tlr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tlr.values = true := by
  decide +kernel
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2372tll c2372tlr (by decide +kernel) c2372tll_closed c2372tlr_closed
theorem c2372trl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372trl.values = true := by
  decide +kernel
theorem c2372trr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372trr.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2372trl c2372trr (by decide +kernel) c2372trl_closed c2372trr_closed
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 23077837537
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0cfcc3e3cf8cfe3334fcdfff00f10fc40f2
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 23077837557
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcf3c03f000c3c30fcc3ff0
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff80f20fc4ccd3f34c3e
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 23077837577
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcf3c03f000c3c30fcc3ff0
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff80f20fc4ccd3f34c3e
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 23077837597
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcfcf0cfc3ff03f0ffc3f3000c3c30f3c3c3c
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc33f0ff8ffe33fcc3e3cf80f23334fcd0fc8cfe
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 23077997237
noncomputable def c2377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00cf03c0ccf0f33c3f030000c3c0303c0c0c0f0
noncomputable def c2377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc7f0f100fc400f10cc30f30cfcc30f0f1
noncomputable def c2377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2377tll c2377tlr
noncomputable def c2377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fe0c0fbf03e0c3fbf0cdfcfc430cd3c3340cf2
noncomputable def c2377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfffcfe033f83cfe3f3f8033f
noncomputable def c2377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2377trl c2377trr
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2377t⟩
theorem c2377tll_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tll.values = true := by
  decide +kernel
theorem c2377tlr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tlr.values = true := by
  decide +kernel
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2377tll c2377tlr (by decide +kernel) c2377tll_closed c2377tlr_closed
theorem c2377trl_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trl.values = true := by
  decide +kernel
theorem c2377trr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377trr.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2377trl c2377trr (by decide +kernel) c2377trl_closed c2377trr_closed
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 2) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 23077997257
noncomputable def c2378tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04058b572a34a3e2d5ca8d00588072a34000000006000548000180a3d200006028f88072a34
noncomputable def c2378tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c6926adf25f1a00037c92c6926adf26347c9ab945000a000e4963478003925000b26ae514b1a00037c9
noncomputable def c2378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77230721) c2378tll c2378tlr
noncomputable def c2378trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x162393574a3478e4d8ae8d1eb9362b80028e4d89e0000b934e08002800048e8d1e0001238002ae4d89e
noncomputable def c2378trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c68d5c9afdf1a00726bf2c68d5c9afc00035726970162b93574a8f8ae4d5d2000001c9a5cb1a00726bf
noncomputable def c2378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815500277202) c2378trl c2378trr
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14996354) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5c80392e4d1c9b26ac0018000), (unpackWindows 7 3 5 0xf8d0b1a51f101631a3c0028000), c2378t⟩
theorem c2378tll_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tll.values = true := by
  decide +kernel
theorem c2378tlr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tlr.values = true := by
  decide +kernel
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77230721) c2378tll c2378tlr (by decide +kernel) c2378tll_closed c2378tlr_closed
theorem c2378trl_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trl.values = true := by
  decide +kernel
theorem c2378trr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378trr.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815500277202) c2378trl c2378trr (by decide +kernel) c2378trl_closed c2378trr_closed
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 2) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14996354) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 23077997277
noncomputable def c2379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10cc30f30cfcc30f00c000c0f030fc0c3f00c
noncomputable def c2379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33430cd3c334f3f1fc3c403f10cfc7f3f1
noncomputable def c2379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c2379tll c2379tlr
noncomputable def c2379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fe0c0fbf03e0c3f8ccf2303cbc0f2033cbccf2
noncomputable def c2379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfffcfe033f83cfe3f3f8033f
noncomputable def c2379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2379trl c2379trr
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2379t⟩
theorem c2379tll_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tll.values = true := by
  decide +kernel
theorem c2379tlr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tlr.values = true := by
  decide +kernel
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c2379tll c2379tlr (by decide +kernel) c2379tll_closed c2379tlr_closed
theorem c2379trl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379trl.values = true := by
  decide +kernel
theorem c2379trr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379trr.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2379trl c2379trr (by decide +kernel) c2379trl_closed c2379trr_closed
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 23077997337
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf3e33f8ffe3f340f203c43f13334c3e
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 23077997357
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccfe3ff803f03c8c3e3c34ccd3f34f3e
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 23077997377
noncomputable def c2382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c2382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff80f20fc4ccd3f34c3e
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2382t⟩
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tl.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382tr.values = true := by
  decide +kernel
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 23077997397
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f13c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3ff803f30fcf3e03f80f23334fcd30f8cfe
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 23077997437
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7cfc3cf3f3cfff3ff030f3f3000c3c30f3c3c3c
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcffe33fbcfe0cfcc3e3cfbfcdf334fcd03c80fe
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 23077997457
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337c0dfc34ccdf3c43f1f0c7f3103c7ff1
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3ef0f8f3e03cbcf2ff37c32fccbff2
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffffe33fbcfe3ff8c3f
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 23077997477
noncomputable def c2386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f343f1f3f3ffc03c4ccd
noncomputable def c2386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2386tll c2386tlr
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefffbf3ef0f8f3effcbf3203cbcf230f80fe
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tll_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tll.values = true := by
  decide +kernel
theorem c2386tlr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tlr.values = true := by
  decide +kernel
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2386tll c2386tlr (by decide +kernel) c2386tll_closed c2386tlr_closed
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 23077997537
noncomputable def c2387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c2387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0cfcc3e3cf8cfe3334fcdfff00f10fc40f2
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tl.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tr.values = true := by
  decide +kernel
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 23077997557
noncomputable def c2388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c2388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff80f20fc4ccd3f34c3e
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tl.values = true := by
  decide +kernel
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tr.values = true := by
  decide +kernel
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 23077997577
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff80f20fc4ccd3f34c3e
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 23077997597
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffc33f3cfcfff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff833f33fcf3e33f83f23f340f230f83fe
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 23078157217
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e0cfc3f23f340f230fbff003c7f3000c3c30f3c0ccd
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 23206317217
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400f1033c400cd3f3c0f3f0000c0f0303c3c0fff0
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc030300f0c033f0c0f8333e0cf343fcd033c83f3e
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 23334317217
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fcf3e0fc8c3e0f0cfcd03c4ccdf3c0030f0c3f30ffc00f2
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 23462317217
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c33f30f8fcd03c8f3e03c7cf0ffc033000c3c30fcc0ccd
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 23526317217
noncomputable def c2395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0cc40f13337cf000c3c30fcc3ff0
noncomputable def c2395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c30cfcc3e33c83f23fc8f3e
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2395t⟩
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tl.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tr.values = true := by
  decide +kernel
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 23590317217
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c3c330f833203c8f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 23654317217
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0c0c3c33cf80f230f80033337ff003c7f3000c3c30f3c0fcd
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 23846317217
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30cfcc3e3f340f23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 24230317217
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc33f30f80f20fc8f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 24294317217
noncomputable def c2400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30cfcc3e3f340f23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2400t⟩
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  decide +kernel
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 24419277257
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc303e0330c00f1000c0f03000c3030cd
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 24483597217
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc337300200c34c30d0c334c331003c4c031000c0f03000cc4c00d
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc33f0330c3cc3cf30c0c030f00c3003cc308303ecc00f3c03
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 2) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 24483757217
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd0c308c0cd00c34c30d0c334c331003c4f030000c3303000cc4c0f1
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc3cc3ccc0c0cc3cf30c3c03cf00f303e300f8303e0300c3303
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 2) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 24483917217
noncomputable def c2404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1c0cc4c331003c4c031000c0f030c00c40331
noncomputable def c2404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c20c00b30020c30830cd00c37030d30c3730cd
noncomputable def c2404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2404tll c2404tlr
noncomputable def c2404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c33300c3c03cf00c0c033000c3003cc00f0c03
noncomputable def c2404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f300fc033fc0cfc3cc30330f0cc33330f3cc3
noncomputable def c2404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c2404trl c2404trr
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c2404t⟩
theorem c2404tll_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tll.values = true := by
  decide +kernel
theorem c2404tlr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tlr.values = true := by
  decide +kernel
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2404tll c2404tlr (by decide +kernel) c2404tll_closed c2404tlr_closed
theorem c2404trl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404trl.values = true := by
  decide +kernel
theorem c2404trr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404trr.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c2404trl c2404trr (by decide +kernel) c2404trl_closed c2404trr_closed
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 24484397217
noncomputable def c2405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400df3c3ff000c3c30fcc0031
noncomputable def c2405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf3e000c0c33308fc23f34c023c08c3e
noncomputable def c2405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2405tl c2405tr
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2405t⟩
theorem c2405tl_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tl.values = true := by
  decide +kernel
theorem c2405tr_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405tr.values = true := by
  decide +kernel
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2405tl c2405tr (by decide +kernel) c2405tl_closed c2405tr_closed
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 24484717217
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d333433103c400df3c3ff000c3c30fcc0031
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc003030c03f3f08c3e3008f023308f3e
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 24485197217
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334030d0033400f1000c0f03000cc4f00d
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc303f00cfc0cc30c0f80c0300c0c03c3
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 24547597217
noncomputable def c2408tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcdc033400f1c03c4000dcc3c00031000c0f0300c3c0c031
noncomputable def c2408tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c2c0f0b30020030b00c230f340002cc33403cdc0f343002
noncomputable def c2408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2408tll c2408tlr
noncomputable def c2408trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c3c0c0303c0c0cc30330cf800030c0f8033ec0cfb0003
noncomputable def c2408trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cff3cc300cff033fc330cccc30fc0f3f030330c3cc3
noncomputable def c2408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c2408trl c2408trr
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x330ccc00), c2408t⟩
theorem c2408tll_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tll.values = true := by
  decide +kernel
theorem c2408tlr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tlr.values = true := by
  decide +kernel
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2408tll c2408tlr (by decide +kernel) c2408tll_closed c2408tlr_closed
theorem c2408trl_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trl.values = true := by
  decide +kernel
theorem c2408trr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408trr.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c2408trl c2408trr (by decide +kernel) c2408trl_closed c2408trr_closed
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 2) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 24548237217
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c40cdf3c0ff0ffc0f30fcc3c3000c0c300cc0cf0
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30cfc33e3cf83030f0803e0f34fcd0308c3e
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 24548397217
noncomputable def c2410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c2410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cd333400d00c433103c430d
noncomputable def c2410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2410tll c2410tlr
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc303030cf3e30f833e000cfc233083c23c080023008302030803e
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2410t⟩
theorem c2410tll_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tll.values = true := by
  decide +kernel
theorem c2410tlr_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tlr.values = true := by
  decide +kernel
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2410tll c2410tlr (by decide +kernel) c2410tll_closed c2410tlr_closed
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 24548557217
noncomputable def c2411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd3fc3ff003c7f3033c3c3000c0c303cc3cf0
noncomputable def c2411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c33f0cf8f3e0c0c3c200f83023f340020308c3e
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2411t⟩
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tl.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411tr.values = true := by
  decide +kernel
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 1) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 24548717217
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30cfc33e3cf83030f0803e0f34fcd0308c3e
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 24549197217
noncomputable def c2413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d03340f13fc3ff03037f3033c3c3000c0c303cc3cf0
noncomputable def c2413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3cf8303030c03e30f80f20f34fcd0fc833e
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2413t⟩
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tl.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413tr.values = true := by
  decide +kernel
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 1) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 24550157217
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30cfc33e3cf83030fc803e0f34fcd03c8c3e
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 24739277217
noncomputable def c2415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfcc3e3334fcd3cfbcf0ffc033000c3c30fcc00f1
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2415t⟩
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  decide +kernel
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 24803597217
noncomputable def c2416tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x174055a6e753d01569b9d4f400026a400059d671500018e59c540028003c35000188a0a04000000328100016720a04c530000281000000006000568000180d4cc0000a0753a000050d
noncomputable def c2416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27a98000302000a0001a38a628000302d4f56759d3753d00789f1998a0000c0805d015674dd4f40559d3753d63969b9d4f5675a6e405d63969b9017401e391405d59d674d
noncomputable def c2416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25058699705) c2416tll c2416tlr
noncomputable def c2416trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xba98f1cd5a9ea63c73568ba9f2ced5a2ea6eb3b56a7a9baced5a9ea7cb3b56a7a9800ad5a2ea6ab3b5680028f11d22000aeb3b488002f2ced222ea6002b56a7a9aaced5a
noncomputable def c2416trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x27a9baceb6b000a3c72dac002baceb6b2ea6ab3adae7a9aaceb6b2ea6eb3adacba9800ab539ea6002ad4c0000f114030000eb3900c00072ce403000001e225c002aaceb6b
noncomputable def c2416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725559417442) c2416trl c2416trr
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 715975970) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1e3801e31cb59d602ac3c479673ace559c00280018000), (unpackWindows 10 3 5 0x353d00ba9ea65d4f53318a6998a53140028000), c2416t⟩
theorem c2416tll_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tll.values = true := by
  decide +kernel
theorem c2416tlr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tlr.values = true := by
  decide +kernel
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25058699705) c2416tll c2416tlr (by decide +kernel) c2416tll_closed c2416tlr_closed
theorem c2416trl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416trl.values = true := by
  decide +kernel
theorem c2416trr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416trr.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725559417442) c2416trl c2416trr (by decide +kernel) c2416trl_closed c2416trr_closed
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 715975970) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 24805197217
noncomputable def c2417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1f037f0df3c3ff000c3c30fcc0331
noncomputable def c2417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3c330fc33f30f8f3eff34cf23fc80c3
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2417t⟩
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  decide +kernel
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 24867597217
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd3ffc000f1033c4fcf0000c0f0303c3c0f3f0
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0cc300cfc333e0ff3403020c0f83f3e
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 2) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 24868237217
noncomputable def c2419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfcc3e3f343023cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2419t⟩
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  decide +kernel
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 24869997217
noncomputable def c2420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfcc3e3f343323cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2420t⟩
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  decide +kernel
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 24870157217
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80c30fc833203c8c3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 25059277257
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc334c0f1f03c430cd3cc33f30c000c0f0300cc3000f1
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33fff3cc033f30cff3cf3cc0f80cf30f3ccfcf3
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 25059277457
noncomputable def c2423tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1eadb5acb407adad6b2d01ea3836cb400280038253d5e000e09407ac1b6b2d000f6b2eb30003c1abacc000edb2eb32af48000180000000006000548000180000e01c2ad00000003281
noncomputable def c2423tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xedb5975c003dad65d7000e383575c0005acb99f01ea01c1afc003c1b65d7000106ae67c0005973383000001c1a5c0000e0d383000a0001238f57800048e0000d5cce0c00036cb99f
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883357633) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b36d6836c01c0706dacb6d9706ac0018000), (unpackWindows 5 3 5 0xf53d5e001c0028000), c2423t⟩
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tl.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423tr.values = true := by
  decide +kernel
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 2) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883357633) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 25123277217
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f30f8ccd3f34f3e3037ff003c7f3000c3c30f3c0f0d
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 25187277217
noncomputable def c2425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc33f3f34c3e3cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2425t⟩
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  decide +kernel
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 25379277357
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc03c7c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfccfe3ff80f33f34c3e3034f0d3334f3e
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 25379277377
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33cccf3c03f000c3c30fcc3ff0
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33f8ffe03ccc3e0fc4ccd3f34f3e
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 25379277457
noncomputable def c2428tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcfc00fc00ff03c3f0f330000c0f0303f0c0ff30
noncomputable def c2428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc337f30dffc37f00d3fff000f103fc7fc0d
noncomputable def c2428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c2428tll c2428tlr
noncomputable def c2428trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf30f0f833fe0fffbffcd0f337fccdfcf34303e
noncomputable def c2428trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc30ff0f3fcf33f3c0fcfc3f00cfcff3f
noncomputable def c2428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2428trl c2428trr
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2428t⟩
theorem c2428tll_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tll.values = true := by
  decide +kernel
theorem c2428tlr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tlr.values = true := by
  decide +kernel
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c2428tll c2428tlr (by decide +kernel) c2428tll_closed c2428tlr_closed
theorem c2428trl_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428trl.values = true := by
  decide +kernel
theorem c2428trr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428trr.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2428trl c2428trr (by decide +kernel) c2428trl_closed c2428trr_closed
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 25379277477
noncomputable def c2429tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d72b9aef3337cae6bbcc4d72f82ef3337c8def7c0cdf2f7bdf0337cbe0bbcc4d72000df000548e0da9c0152b9b6a7000041a71800000000060005480001800001369c60337c806f7c0
noncomputable def c2429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xae6ef7c32baf9bbdf0caeae6e37c32b8002c1a748e000b369d23af9b8df0caebe6ef7be196f9b8def865ae6ef7be194a9a806f8650000d38ca040028003825ae6e37be194002800048e
noncomputable def c2429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2429tll c2429tlr
noncomputable def c2429trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xab9ae69c0548df05d7000135cda5c0000070697000105cda5c002be0b9a700003834e0ca9ac173cb62a6b35cf2daf9bcd73caebe6f05cf2bab9bcd73cae2a6a01c32d80002e6d383
noncomputable def c2429trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b9bae6b9e7be6eb9ae79ef9bbe0b9e72a6af82e79eb9bbe0b9e72a6ab9ae79f37cc1735df4d7335cd77f37cbdf05df015335cd75d35cbdf05df4d7305cd77f37ccd735df
noncomputable def c2429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22751426007) c2429trl c2429trr
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996747844782) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9ae705cdef80df000e0f7bc6f7806f5cda3835735be0b9b4f069c0018000), (unpackWindows 8 3 5 0xcdf29ae6f9bd7372a6a02a40028000), c2429t⟩
theorem c2429tll_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tll.values = true := by
  decide +kernel
theorem c2429tlr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tlr.values = true := by
  decide +kernel
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2429tll c2429tlr (by decide +kernel) c2429tll_closed c2429tlr_closed
theorem c2429trl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429trl.values = true := by
  decide +kernel
theorem c2429trr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429trr.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22751426007) c2429trl c2429trr (by decide +kernel) c2429trl_closed c2429trr_closed
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996747844782) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 25379277577
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcf3c03f000c3c30fcc3ff0
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f33f8ffe03ccc3e0fc4ccd3f34f3e
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 25443277257
noncomputable def c2431tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04059b570a34a3e6d5c28d00598070a34000000006000548000180a3d200006028f98070a34
noncomputable def c2431tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d1f06ae135f3a41ab7c1000b06ae135f3a00037c1000a000e09674780038252ce8000df04b3a41ab7c1
noncomputable def c2431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68842113) c2431tll c2431tlr
noncomputable def c2431trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c1a5c0000e0d3830000b834e0e7478e0d9ae9d1e00012380028e0d99e000ab83667a747ae0d9ae
noncomputable def c2431trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa3e6b83574e8f98e0d5d30166b83574df3a35706bf2ce801c1afdf3a00706bf2ce8d5c1afc0598e0d5d3
noncomputable def c2431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56034967) c2431trl c2431trr
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5c00382e0d1c1b06ac0018000), (unpackWindows 7 3 5 0xf9d0b3a51f301673a3c0028000), c2431t⟩
theorem c2431tll_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tll.values = true := by
  decide +kernel
theorem c2431tlr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tlr.values = true := by
  decide +kernel
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68842113) c2431tll c2431tlr (by decide +kernel) c2431tll_closed c2431tlr_closed
theorem c2431trl_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431trl.values = true := by
  decide +kernel
theorem c2431trr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431trr.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56034967) c2431trl c2431trr (by decide +kernel) c2431trl_closed c2431trr_closed
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 25443277457
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d6f06af134b5baf0bc4dadde000e0940004da7281000a000e094b5b80037c10000000ca0405ab573bb4016b85ceed2ef48000180000000006000548000180016a01c2ed000041a7281
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16ad5e177c05ae1785df000abc2e75cb5b80706bf000b06ae75c05a8e0d5df0000d5cda5c0002e6d383000001c1a5c002ae6da9eadde00012380028e0da9e00003834e0c0006173697
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x185e1abc61736ae601c17368e0d5e1706ac0018000), (unpackWindows 5 3 5 0x16b7016b5bbc0028000), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 25507597217
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333400d0c340cdf3c3ff000c3c30fcc00f1
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00cc33303ccc3e3f340c20f08f3e
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 1) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 25507917217
noncomputable def c2434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fc0f330f8f3e0fccfcd03c4ccdf3c0030f0c3f30ffc03c2
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2434t⟩
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 1) c2434t.values = true := by
  decide +kernel
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 25508237217
noncomputable def c2435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc33f30f8fcd0f08f3e03c7cf0ffc033000c3c30fcc0ccd
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2435t⟩
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 1) c2435t.values = true := by
  decide +kernel
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 25508397217
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0cc40f10c37cf000c3c30fcc3ff0
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf803303ccfc20308cc20f08c3e
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 1) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 25508557217
noncomputable def c2437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cf80f30f080020c08c3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2437t⟩
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 1) c2437t.values = true := by
  decide +kernel
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 25508717217
noncomputable def c2438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0ccc0f330f80c20f08f3e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2438t⟩
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 1) c2438t.values = true := by
  decide +kernel
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 25509197217
noncomputable def c2439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfcc3e3f343f23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2439t⟩
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 1) c2439t.values = true := by
  decide +kernel
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 25509517217
noncomputable def c2440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340f13337cf000c3c30fcc3ff0
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f330f8f3e03cc33f
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2440t⟩
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tl.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 1) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 25510157217
noncomputable def c2441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30cfcc3e3f343f23cfbff003c7f3000c3c30f3c0ccd
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2441t⟩
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 1) c2441t.values = true := by
  decide +kernel
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 25510317217
noncomputable def c2442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc33f3cf83f230f80f33337ff003c7f3000c3c30f3c0fcd
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2442t⟩
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 1) c2442t.values = true := by
  decide +kernel
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 1059933257
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f13333cccc0c7cf03033c3000c0c3033c3c0c
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ec0ccffdfff4c02f3f43fd03f70fd33f73fd
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 1) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 23076733257
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfd00d1bb1d3f40346ec400000032812e500000a06f940000281000a000f2b40079a2cd4c7e9e68b353005c800040c000000006000558000180d5fa0002a6357c8000454
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa68b279dfab9a2c9e7d3f5164df78b940006897be50001a25f57c80d16227eae001bb180004593796ca0a0000c08002800058e017203458880fd45937de
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2176340548853) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a268b00030000), (unpackWindows 11 3 5 0x1a7e80fd6af90172fd5dfa7800fbe505ca00028000), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 2) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2176340548853) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 1059933277
noncomputable def c2445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc70f000c3c3003c3c0c
noncomputable def c2445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfef3fb002ffc4cfdf3f4c3e
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2445t⟩
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tl.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445tr.values = true := by
  decide +kernel
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 1) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 484733277
noncomputable def c2446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3e300fcfd03f4cfdc008c3d03c403d303003030c3c30f033c3d
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2446t⟩
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 1) c2446t.values = true := by
  decide +kernel
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 548733277
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300fbcfdc008c3e03f7c0c03c7c3000c0c303030cfd
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 1188733277
noncomputable def c2448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3333f8c3e03fbcfef3f40f133f4c0c00c3c30f033002
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2448t⟩
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 1) c2448t.values = true := by
  decide +kernel
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 486333277
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4f3dc3c7ccc03c433df033cf03033c3000c0c3033c0ccc
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30f03efff703230f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 1) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 550333277
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdc3c7ccc03c40fdf033cf03033c3000c0c3033c0ccc
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cf3e0cfb33efcfb032c0f8ffd0ff73fdfff4c3e
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 1190333277
noncomputable def c2451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c2451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf330f83fef3f7032c0fb3fe
noncomputable def c2451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2451tl c2451tr
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2451t⟩
theorem c2451tl_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tl.values = true := by
  decide +kernel
theorem c2451tr_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451tr.values = true := by
  decide +kernel
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2451tl c2451tr (by decide +kernel) c2451tl_closed c2451tr_closed
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 229853297
noncomputable def c2452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc70f000c3c3003c3c0c
noncomputable def c2452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3f8032ffc4cfdf3f4c3e
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2452t⟩
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tl.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452tr.values = true := by
  decide +kernel
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 1) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 550173297
noncomputable def c2453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb00303fbc3230f8cfef3f40f133f4c0c00c3c30f030c32
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2453t⟩
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  decide +kernel
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 3811293297
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7c0c00c3c3030300f1
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf330fb03333cc3cf
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 5091293297
noncomputable def c2455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ec3c4cfdf3f7c0c00c3c3030300f1
noncomputable def c2455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3c3fb03333cc3cf
noncomputable def c2455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2455tl c2455tr
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2455t⟩
theorem c2455tl_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tl.values = true := by
  decide +kernel
theorem c2455tr_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455tr.values = true := by
  decide +kernel
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2455tl c2455tr (by decide +kernel) c2455tl_closed c2455tr_closed
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 16611293297
noncomputable def c2456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcf3c0cccf30ffccfdf3f7c0c00c3c3003c4c3e
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2456t⟩
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 1) c2456t.values = true := by
  decide +kernel
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 17891293297
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfcfec0cfcf330f8cfdf3f7c0c00c3c3003c4cfe
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 10276253397
noncomputable def c2458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c03e33f400230fbc0c03c7c3000c0c3030300fd
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2458t⟩
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  decide +kernel
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 10277853397
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccfe003c03e33f403230f83f1f0300f103c003030c3c3030300fd
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 1) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 15396253397
noncomputable def c2460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30fbcfdf00803f03c4c31f0c4c0c00c3c30f030cfd
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2460t⟩
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 1) c2460t.values = true := by
  decide +kernel
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 15397853397
noncomputable def c2461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4ccc00c3c30f033ccc
noncomputable def c2461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffc3ef3f7c3230f8c3f
noncomputable def c2461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2461tl c2461tr
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2461t⟩
theorem c2461tl_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tl.values = true := by
  decide +kernel
theorem c2461tr_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461tr.values = true := by
  decide +kernel
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 1) c2461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2461tl c2461tr (by decide +kernel) c2461tl_closed c2461tr_closed
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 20643293397
noncomputable def c2462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f4c3e0c0c0cc00c3c30f0300f1
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2462t⟩
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  decide +kernel
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 21283293397
noncomputable def c2463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4cfd03c4cccf330cf1fc33cf0f033f3000c3c3003c00cc
noncomputable def c2463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f0cccc3f0cfcf3efcf8c3e3ff7ffdf0f8cfe
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2463t⟩
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  decide +kernel
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 23076253397
noncomputable def c2464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c3c33f0cfcc3cf000c3c300cc0c0c
noncomputable def c2464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03f803f30fcc3e33f4ffd0308f3e
noncomputable def c2464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2464tl c2464tr
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2464t⟩
theorem c2464tl_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tl.values = true := by
  decide +kernel
theorem c2464tr_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464tr.values = true := by
  decide +kernel
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2464tl c2464tr (by decide +kernel) c2464tl_closed c2464tr_closed
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 23077853397
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc303f0ffc3f3000c3c30f3c0c0c
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f33f8ffe00fcc3e3cf8ffd0fc4cfd03c80fe
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 1) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 1059933457
noncomputable def c2466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c2466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0230f8ffd33f7cfd0ff7ffd
noncomputable def c2466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2466tl c2466tr
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2466t⟩
theorem c2466tl_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tl.values = true := by
  decide +kernel
theorem c2466tr_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466tr.values = true := by
  decide +kernel
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2466tl c2466tr (by decide +kernel) c2466tl_closed c2466tr_closed
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 10276733457
noncomputable def c2467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc3e303c03ef3f7c0230f80fdf0c40f130f003030c3c30f0f0cfd
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2467t⟩
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  decide +kernel
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 23076733457
noncomputable def c2468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbc0230f8cfe33f7c3103c4c3c00c3c30f0f3cfd
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2468t⟩
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 1) c2468t.values = true := by
  decide +kernel
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 10278333457
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7cfcf0c40f1f3c3c3c00c3c3033c0cfc
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf3efcf8ccff0c8c3e0ff4ffdfff433e
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 23078333457
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef3f7c3230f8ffe
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 1) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 1059933477
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3cf000c3c3033c3c3c
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3ef0fbffdf3f43fd3ff7c02
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 10276733477
noncomputable def c2472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0f8c0f00fbcfdf008c3e03f7c3c03c7c3000c0c3030f0cfd
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2472t⟩
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  decide +kernel
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
noncomputable def c2473M : Machine 4 := unpackMachine4 23076733477
noncomputable def c2473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f8c3e03fbcfef3f40f133f4c3c00c3c30f0f3c02
noncomputable def c2473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2473t⟩
theorem c2473t_closed : every (GhostNGram.checkLocal c2473M c2473S 1) c2473t.values = true := by
  decide +kernel
noncomputable def c2473 : VerifiedNonhalting4 := ⟨c2473M,
  GhostNGram.check_neverHalts c2473M c2473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2473t_closed)⟩
noncomputable def c2474M : Machine 4 := unpackMachine4 10278333477
noncomputable def c2474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7cfc03c4cfdf3c3c3c00c3c3033c0cfc
noncomputable def c2474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf3efcf8ccf30fbc3e3ff7ffdf0c833e
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2474t⟩
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tl.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474tr.values = true := by
  decide +kernel
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 1) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 23078333477
noncomputable def c2475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe30fbc3e3ffbcfd03c4cfd33f0030f0c3c3cf3f3c32
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2475t⟩
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 1) c2475t.values = true := by
  decide +kernel
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 9571293497
noncomputable def c2476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303fcfd03f4cfd30f8c3d03c403d30f003030c3c30f0f3c3d
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2476t⟩
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 1) c2476t.values = true := by
  decide +kernel
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 10851293497
noncomputable def c2477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f30fbcfd00fbc3e03f7c3c03c7c3000c0c3030f0cfd
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2477t⟩
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 1) c2477t.values = true := by
  decide +kernel
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 23651293497
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc03f3f40f133f4c3c00c3c30f0f0c3e
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 1) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 10211293497
noncomputable def c2479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7cfc03c4c3df3c3c3c00c3c3033c0cfc
noncomputable def c2479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc3ef0cfc0f0ff4ffdfcf4cfdf3f7ffd
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2479t⟩
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tl.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479tr.values = true := by
  decide +kernel
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 1) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 11491293497
noncomputable def c2480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7cfc03c4cfdf3c3c3c00c3c3033c0cfc
noncomputable def c2480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccf0cf8f3efff4c3ef0fbf3e
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2480t⟩
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tl.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480tr.values = true := by
  decide +kernel
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 1) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 24291293497
noncomputable def c2481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c2481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2481t⟩
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tl.values = true := by
  decide +kernel
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481tr.values = true := by
  decide +kernel
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 1) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 8997533597
noncomputable def c2482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4c3dfff3cfc3ff0331f0f0ff0ffc0cf000c3c30f3c0cfc
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccff03cccf0f3ccf23fc83fd3cf4cfd3ff4c3e
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2482t⟩
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tl.values = true := by
  decide +kernel
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 1) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 10276253597
noncomputable def c2483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffcf0f3f3c33f3cf03fc3f3000c3c3033c3ff0
noncomputable def c2483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c33e3cf8ccf3ff430203c4cfd0ff4c3e
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2483t⟩
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tl.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483tr.values = true := by
  decide +kernel
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 1) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
