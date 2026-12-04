import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c2586M : Machine 4 := unpackMachine4 12006341217
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001a38059800058d000a000e6d66b280003820000000ca0400041c82810000000060005680001802cd60000a0400055c8281
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29dd084f00010755c5c00055d5717016603ba0bcb358007717000aeabaa88000420e4030000eab900c0003a10717
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740354722) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55d583aae840ee83aae841c03b80038000), (unpackWindows 4 3 5 0x16659ac0028000), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740354722) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 12070341217
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83a0e0800280039b59aca0000e0800000032810000000060005680001802cd60000a04059800058d
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa774213c0003a10717016603ba0bc000420e403000a0001a380001d074030000e41d00cb358007717
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68977538) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d081dd0841c03ba0e420e8720e741c0038000), (unpackWindows 4 3 5 0x16659ac0028000), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68977538) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 12262341217
noncomputable def c2588tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa000e6d415580eecc1016600016340003a17aa50001085ea94004edd0bc02cd60000a04004ba10bb800000000600056800018000127742f000000003281
noncomputable def c2588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2abc8007dbaaaf203ef6e800aba105dd9aca0000e08002800068e0557b74330400a9dd05dd0556edbb304155ef6ecc10556774330400aedd05dd
noncomputable def c2588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91703667905) c2588tll c2588tlr
noncomputable def c2588trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cd6001dc5c0003a10717aaf3bdbb708000420e4830000e84120eabc80eedc2aaf27dbb70aabcbb7bdbaaaf3b76f6eaabc9f7bdbaaaf3bdef6eaabcbb6edc2
noncomputable def c2588trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x155bb7b7670557bdedd9c1559ddb7670557b76dd9c1559f7b767000a774213c0006dd0857002a7dba0bc00abb6e82f002bbdba0bc15580fb767
noncomputable def c2588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24025950255) c2588trl c2588trr
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936849415610) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1bdeddbd9f7bdbb6776c07dba10dba077437b73b6e3edc03b80038000), (unpackWindows 6 3 5 0xa80b3055659ac0028000), c2588t⟩
theorem c2588tll_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tll.values = true := by
  decide +kernel
theorem c2588tlr_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tlr.values = true := by
  decide +kernel
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91703667905) c2588tll c2588tlr (by decide +kernel) c2588tll_closed c2588tlr_closed
theorem c2588trl_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588trl.values = true := by
  decide +kernel
theorem c2588trr_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588trr.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24025950255) c2588trl c2588trr (by decide +kernel) c2588trl_closed c2588trr_closed
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936849415610) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 12326341217
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9bba19cba026f0ce72ea6b2800038200130cbaf44004e72ebd1000a0001a38059800058d000a000e6d4b3580002810000000060005680001800000000ca04004ba10bb9
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x130ce5d7c004e73975f016603ba0bc0029dd084f0012e865d7c0003a1071700010cba89c00065d4483026e7743308000420e4832cd6001dc5c000672ea27
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41849953466) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x339cc3397432e840ee8672e865c03b80038000), (unpackWindows 5 3 5 0xb32cd600240028000), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41849953466) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 12646341217
noncomputable def c2590tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59ba105dd9aca0000e08b35edd0cc1000a000e6d4b359dd0cc1000b085e754000000328100010724a0405aba10bb80000000060005680001802cd60000a04059800058d
noncomputable def c2590tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2cd6776dd9cb35eddb7670166edba0bc0029dd084f000bb74213cb3580077170000e841c5e6bcbb6edc2000b083aa9a6bc80eedc20001083920c05980ee82f
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090318) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x36ed9ddb7421b740ee83b6e841c03b80038000), (unpackWindows 4 3 5 0x16659ac0028000), c2590t⟩
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tl.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tr.values = true := by
  decide +kernel
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090318) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 12710341217
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93a4e0800280039b59aca0000e0800000032810000000060005680001802cd60000a04059800058d
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa774213c0003a10717016603ba0bc000420e483000a0001a380001d274830000e49d20cb358007717
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68981634) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1d081dd0841c03ba0e4a4e9724e749c0038000), (unpackWindows 4 3 5 0x16659ac0028000), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68981634) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 20518341297
noncomputable def c2592tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f4f0fd3c0f7f031003c7f03d3cf33f3f00cf3033f0000c0f0303cfc3f3cc
noncomputable def c2592tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fcc0fffc0c8303ef03fc3ffd3fff7f3fd0cff4f3fd03ff7fffd
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2592t⟩
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tl.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592tr.values = true := by
  decide +kernel
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 2) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 20518341377
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fd0c3f4f0fd3c0f7f031003c7f03d3cf33f3f00cf3033f0000c0f0303cfc3f3cc
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3fcf80f3e0fcfbff3efc0c8fffdffff40ffd3cff7f3fd0fff4303e
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 2) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 20518341497
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0c8cfdf3f4c3e03c7ffcf0c43fc00c3c303ff3c3d
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 20518341577
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f7f031003c4f3fc000c0f0300cff3f3fc
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fffffe3c3fc3ffefc0c8303e03ff8fffe
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 21798341217
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0c8ffdfff4c3ef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 23078341237
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c4ccc00c3c30c033ccc
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3fef3f7c3230fb3fe
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 23078341257
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1c3c703df330c3100c3c303333c31
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fc3fef3f7c3230fb3fe
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 23078341277
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d3333ccc00c0c30f0c3c31
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffec0f8c3e33f7cfdf0c83fe
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 23078341337
noncomputable def c2600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c30c0cf03030cf3c3ff000c3c30fcc000c
noncomputable def c2600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1f3c7ff1ff33c313333ccc3f33f31
noncomputable def c2600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2600tll c2600tlr
noncomputable def c2600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcf2ffc8c3efff7c3233f7cfd3ff7f32
noncomputable def c2600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffefcfbcfe0ffbffe
noncomputable def c2600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2600trl c2600trr
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2600t⟩
theorem c2600tll_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tll.values = true := by
  decide +kernel
theorem c2600tlr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tlr.values = true := by
  decide +kernel
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2600tll c2600tlr (by decide +kernel) c2600tll_closed c2600tlr_closed
theorem c2600trl_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600trl.values = true := by
  decide +kernel
theorem c2600trr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600trr.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2600trl c2600trr (by decide +kernel) c2600trl_closed c2600trr_closed
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 23078341357
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf4cf1f3c7c3df333c3100c3c3033300f1
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff30fbc3e33f7cfdf0c83fe
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 23078341377
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c7c3d33f4cccf330cf000c3c30f3c3c31
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffe0cf8f3efff7c3230fbf3e
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 23078341437
noncomputable def c2603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c30f0f3cfc
noncomputable def c2603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef3f7c3230f8ffe
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  decide +kernel
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 23078341457
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0c8c3e3ff8cfd03c7c3df3f0030f0c0cfcf0c7cfd
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 23078341477
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f7cfc00c3c3033f3c31
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef0c8c3ef0f8ffe
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 23078341537
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0c8c3ef0f4cfdf3f4cfe
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 23078341557
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f7cfc00c3c3033f3c31
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33fcc3e3ff7ffdf0c83fe
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 23078341577
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0c8c3e3ff8cfd03c7c3df3f0030f0c0cfcf0c7cfd
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 24486341217
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd03c4c3d00c3c30f0c7c3d
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3c3fff7c3230f8cff
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 24742341217
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffd3cff7f3fd0c3f4f03dfc0f7f0fd003c4fff0fc0c40f30000c0f0303cfc00cf1
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fc0fc33c3fc303effff7f0320fcf833ff
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 24806341217
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f433100c3c30f0c40f1
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3fc8c3e0f0fcff
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 24870341217
noncomputable def c2612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fbf03200cc80f32003c4f03d000c0f030fc0c430fd
noncomputable def c2612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff03f0cf0fffc3fff3ff
noncomputable def c2612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3267) c2612tl c2612tr
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2612t⟩
theorem c2612tl_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tl.values = true := by
  decide +kernel
theorem c2612tr_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612tr.values = true := by
  decide +kernel
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 2) c2612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3267) c2612tl c2612tr (by decide +kernel) c2612tl_closed c2612tr_closed
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 25126341217
noncomputable def c2613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f40f100c3c30f0c7c3d
noncomputable def c2613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0c8c3e0fcfcff
noncomputable def c2613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2613tl c2613tr
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2613t⟩
theorem c2613tl_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tl.values = true := by
  decide +kernel
theorem c2613tr_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613tr.values = true := by
  decide +kernel
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2613tl c2613tr (by decide +kernel) c2613tl_closed c2613tr_closed
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 25510341217
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff30f83f3f3ffc3233f7cfd03c4030f0c3c31f0f43f2
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 3811957217
noncomputable def c2615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0fd33f7cfd03c70f100c3c30c0c40fd
noncomputable def c2615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cc0fc0cccf3f3cfc0f
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2615t⟩
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  decide +kernel
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 2596277577
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f8f00fcc008f0c20c0fbc031003c7c03c000c0f0300ccf030fd
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 2) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 2597877337
noncomputable def c2617t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc3f303e3c03f30320f3f73cfd0c0f830fd003c7c0f1f033000303c0c0f330f00c730fd
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c2617t⟩
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617t.values = true := by
  decide +kernel
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 2597877537
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fd0c3f400f1300c7c031303f4f3f0303f033f0000c0f030ccfc3c0fc
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3cf3cfcc03cf00f0cf3f3ffdcc0cbcffd03ff4cffd0fff4303e
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 2597877557
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c40fc00c3c30f0f30fc
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f8cfef3fbcfd3fc7ff133f4c32
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 2597877577
noncomputable def c2620t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffe3c03cf3f20c3f730320c0f83ffcf00c7c0fc000c0f0300cff000f1
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c2620t⟩
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 2) c2620t.values = true := by
  decide +kernel
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 2598197277
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03c70f1c3f4cccf333c3000c0c303033031
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cffe0ffb3fefff8c3e03fbcf230c8cf2c0fb0fe
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 2598197537
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f430fd003c4c031f00c4c0fd303f0f3f0cc0f033f0000c0f030ccfc3c0fc
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3cf3cf3c03fc0fecc03c33cf0c0fb3ffdcc0cbcffd03ff4cffd0fff4c0fe
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 2) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 5092757217
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0ccc0fc0f8c3e30cfc0f
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 3877877217
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd33c3cf000c0c30f0c00f1
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfc0cb03ecff4ffdfff4c3e
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 3878197297
noncomputable def c2625tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c433cc3cf3030cc000c030303c0c0f0cc
noncomputable def c2625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cbc032303cb0032003f700fd0c3f4c032
noncomputable def c2625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2625tll c2625tlr
noncomputable def c2625trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff803fec0ffb003e3c3c833f23cfc8303e
noncomputable def c2625trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033cf00f3033fc00fc3ff83ffe3003c300f
noncomputable def c2625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2625trl c2625trr
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3c3f0cc00), c2625t⟩
theorem c2625tll_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tll.values = true := by
  decide +kernel
theorem c2625tlr_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tlr.values = true := by
  decide +kernel
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2625tll c2625tlr (by decide +kernel) c2625tll_closed c2625tlr_closed
theorem c2625trl_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625trl.values = true := by
  decide +kernel
theorem c2625trr_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625trr.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2625trl c2625trr (by decide +kernel) c2625trl_closed c2625trr_closed
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 2) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 3878197497
noncomputable def c2626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3ffbffe30f8cf2f3c83fef3f40f133f4cfc00c3c30f3f3032
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  decide +kernel
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 4326357217
noncomputable def c2627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f03cc3ef3f7032330cf3dfcf40f100c3c300cf4cfd
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  decide +kernel
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 4390357217
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f70fd33f43fdc3c7cf003c7c3000c0c3033c00fd
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f330fcc3f03f33e3cf8c3ec0cb03e0cfbf3e
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 4966357217
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccf30f8cf3fff7032c0fbcf3
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 6308757217
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e0330833c203f0830fd000c0f030003c4f0c2
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f03fccf00f0cc3cccf300ccc0f33303cc03f3
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 2) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 2) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 2) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 6310357217
noncomputable def c2631tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a73bcc22c240027368002800058e016a00272c80006f3bcba000a000eab400024e93820000000060005580001800000000ca040006f29382
noncomputable def c2631tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6779483016a000183ed2b00004830000749d20c000652748395a5bcef368b56000048303a49cef36a569273bcda03a5bcef36a12b0000483
noncomputable def c2631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2570806402266) c2631tll c2631tlr
noncomputable def c2631trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58000996774ac002659dd2b6779dcbb4ad9de772c002813985774ac04e772ed2b0139dcb2c240002c9e5690000b27016004e772c0076779dcb
noncomputable def c2631trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x95a59de6dbc0e90139b6f95a404e6dbc0e96779b6f001dbcee59dd2b6f3b967001c9cee59dd2b273b967b4ac9cee59ed2b6f3b967
noncomputable def c2631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103919216999) c2631trl c2631trr
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108500759) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x379da73bcef204e7794a4e90013949ce938000), (unpackWindows 10 3 5 0x2d2b3a56016b2b48b0901d2016000380028000), c2631t⟩
theorem c2631tll_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631tll.values = true := by
  decide +kernel
theorem c2631tlr_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631tlr.values = true := by
  decide +kernel
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2570806402266) c2631tll c2631tlr (by decide +kernel) c2631tll_closed c2631tlr_closed
theorem c2631trl_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631trl.values = true := by
  decide +kernel
theorem c2631trr_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631trr.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103919216999) c2631trl c2631trr (by decide +kernel) c2631trl_closed c2631trr_closed
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 2) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108500759) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 7779317357
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03c4cf1f3c4c0c00c3030f0c3c0c
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03f00cc3ef0f4cfdf3f7c3e
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 7971317357
noncomputable def c2633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f03c00333f4c3ec00f0f100f4c0c00c3c3003c703d
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2633t⟩
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  decide +kernel
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 8163317357
noncomputable def c2634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f4c3e300c0f100c3c30303003d
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2634t⟩
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  decide +kernel
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 8291317357
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e300c00f03c403d00c3c303030cfd
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 8419317357
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f4c3e30cc0f100c3c30303003d
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 8611317357
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30f8cfdf3f4c3330f40f100f4c0c00c3c30f033c3d
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 8867317357
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e03f8c3303c403d00c3c303030cfd
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 8931317357
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3030f0c03c7f3000c3c300cc3cf0
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03ff0f033cc333ff4c3e3cf8f33
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 7715317397
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e003c0f100c3c303030cfd
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 7718357457
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0fbc0f333fc32f3c4cfdf3f4c3e
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 7715317577
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e03f80f100c3c3030f0cfd
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 7715317597
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033cf3e3ff4c3ef03c0f130f0f3cfcc0030f0c0330f3c0cfd
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 9126357217
noncomputable def c2644tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7f3103c70f10cc733100c3c30c0c4f31
noncomputable def c2644tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff70fd33f7cfdccf4f3d30f7c3d0cf7f3d
noncomputable def c2644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2644tll c2644tlr
noncomputable def c2644trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0fc03330fcc3ffc8c3e33cbcf23fc8c03
noncomputable def c2644trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f0cf303fc0f033cccf
noncomputable def c2644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c2644trl c2644trr
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2644t⟩
theorem c2644tll_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tll.values = true := by
  decide +kernel
theorem c2644tlr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tlr.values = true := by
  decide +kernel
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2644tll c2644tlr (by decide +kernel) c2644tll_closed c2644tlr_closed
theorem c2644trl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644trl.values = true := by
  decide +kernel
theorem c2644trr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644trr.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c2644trl c2644trr (by decide +kernel) c2644trl_closed c2644trr_closed
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 9189877217
noncomputable def c2645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c4cf000c0c30f0c3cf0
noncomputable def c2645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7f3d03f733d30f7c3d0cf4f3d
noncomputable def c2645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2645tll c2645tlr
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fcc3f00ccc3303cc3ec0cb03e3ff7cfd0ff73fdfff4c03
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2645t⟩
theorem c2645tll_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tll.values = true := by
  decide +kernel
theorem c2645tlr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tlr.values = true := by
  decide +kernel
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2645tll c2645tlr (by decide +kernel) c2645tll_closed c2645tlr_closed
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 9379317577
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e03fbc0303c4c3d00c3c3030f0cfd
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 9766357217
noncomputable def c2647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df0f433d3cf40f100c3c30f0c4c3d
noncomputable def c2647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cfc0f333fc33f3f7c3230f8cf3
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2647t⟩
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  decide +kernel
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 9830357217
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cf4f3dfcf4c3d00c3c3003c7c3d
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cfc0f333fc33f0c8c3ef0f8cf3
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 10019317577
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e0ffbc3303c4c3d00c3c3033f0cfd
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 10211637217
noncomputable def c2650tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40f1c3c403dccc4f3100c3c300cc7f31
noncomputable def c2650tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc3f4cfdf3f4f3df0f433dccf7f3d
noncomputable def c2650tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2650tll c2650tlr
noncomputable def c2650trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff330f8c33f308fc2ff0bc33
noncomputable def c2650trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff03c0cfc33fccf
noncomputable def c2650tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c2650trl c2650trr
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2650t⟩
theorem c2650tll_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tll.values = true := by
  decide +kernel
theorem c2650tlr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tlr.values = true := by
  decide +kernel
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2650tll c2650tlr (by decide +kernel) c2650tll_closed c2650tlr_closed
theorem c2650trl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trl.values = true := by
  decide +kernel
theorem c2650trr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650trr.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c2650trl c2650trr (by decide +kernel) c2650trl_closed c2650trr_closed
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 10213237217
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd33c8cfd3cf7f3df3f4c3df0f433100c3c3003c433d
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3cff3ffcccf330fbc33f3cfc0f
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 11686357217
noncomputable def c2652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f033c00f000c303303ccfd30c803100c3c3003c4c3e
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2652t⟩
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  decide +kernel
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 11750197217
noncomputable def c2653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003c03203c80f100c3c3033f43f2
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2653t⟩
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  decide +kernel
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 11939317217
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303ccfd00c3c3003c4c3e
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 12068277217
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f33f400200c3c3003c4c3e
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 12070197217
noncomputable def c2656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003c03203c80f100c3c3033f43f2
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2656t⟩
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  decide +kernel
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 12326357217
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c8ffd03c4cfdf0cbff030c7f3000c3c30f3c0f31
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03c03330f8f3e003c30f
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 12579317377
noncomputable def c2658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03330f8cfe003c0f10fc40f000c3c30f030cfd
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2658t⟩
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  decide +kernel
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 12579317577
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03330f8cfe003c0f10fc40f000c3c30f0f0cfd
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 12707797217
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03300f8c3e003c0fd33f7c3000c0c3003c40c2
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 12707957217
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f33f40c200c3c3003c4c3e
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 12708277217
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203c4cfd3ff7f3000c3c300cc3cf0
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cf0ffc3cc0f3cf8033003fc0f
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 12708597217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30233f4ffd000bcf000c3c30fcc00f1
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3c00f30f8f3e00ccc0f
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 12708757217
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f4ffd030bcf000c3c30fcc00f1
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cf0ffc3cc0f00cc333003fc0f
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 12709397217
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f33f40f200c3c3003c4c3e
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 12709557217
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f33f40f200c3c3003c4c3e
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 12710197217
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e00cc00f33f40f200c3c3003c43f2
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 12710357217
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cc3f3003c0f20fc80f100c3c3033f4c3e
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 16611957217
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3cf03333cfc3ff008cfdf3f7c3100c3c3003c4c3e
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 15396277397
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30fbcfdf00803f03c4c31f0c4c0c00c3c30f030cfd
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 15396277537
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e33f8ffe33f7cfdf0c40f10fc7c02
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 15396277577
noncomputable def c2672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f03fbc0230f8cfe33f7c3103c4c3c00c3c30f0f3cfd
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  decide +kernel
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 15397877337
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2c658a5c2dd60000a04054cb146c82dd679464f0b75c65193c000a79629700004b14914016e03cb0b000062921800000000060005480001802dd6001e45005bca32c2c
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16e000163c05bcb145b7000b8a4923aeb780f28e2badf28ca388b75c6587d1baca0000e08002e28dba50001490ca040028003ba52dd67961f44002800048e
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x232c1e5896298a4a51900f28ca279440038000), (unpackWindows 4 3 5 0x16e5bac0028000), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 2) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 15397877397
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7ccc00c3c303333c31
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc3ef3f7c3230fbc3f
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 15397877537
noncomputable def c2675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c2675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30f8cfe3ffbcfd03c43f133f7c32
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2675t⟩
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tl.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675tr.values = true := by
  decide +kernel
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 15397877577
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ffbc3230f8ffe33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 15397877597
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffc3230f83ff33f7c3103c4cfc00c3c30f3f3cfd
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 15398197277
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd03c70f1c3f4cccf333c3000c0c30f033c31
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcffe0ffb3fefff8c3e33fbcf2f0c8cf2c0fbcfe
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 15398197537
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe3ffbc320fc4cfdf3f4c3e
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 17699957217
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7cf000c3c3033c00f1
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3efff7c0230fb033
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 16676277597
noncomputable def c2681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0fcc3ef0f80fff3f40f133f4c3c00c3c30f0f3c02
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2681t⟩
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  decide +kernel
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 16677877597
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0f8cfef3f8cff
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 18149877217
noncomputable def c2683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc3efff7032f00c3fd33f7cfdf3c0030f0c0cf003c4ffd
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2683t⟩
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  decide +kernel
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 18339317377
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30fbcfd00fbc3e03f7c0c03c7c3000c0c303030cfd
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 18339317577
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0fccfe30f80fef3f80f133f4c3c00c3c30f0f3cfd
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 18979317377
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f133f7cfdf3c0ccc00c3c3033c3ccc
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fcf3efff4c3e0cfbf3e
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 18979317577
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fcffe30f83fefff80f133f4cfc00c3c30f3f3cfd
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 21731317257
noncomputable def c2688tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0f0fc033f0ccfc303f0000c0f03000fc0c3f0
noncomputable def c2688tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ccfc33003ccc0f3330cc0033300cc0c330f0cc
noncomputable def c2688tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2688tlll c2688tllr
noncomputable def c2688tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cff30ffccfff33cfcc03f330fcc33f303fcc
noncomputable def c2688tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc73ff13ffc7cff103fc70ff133fc43ff1
noncomputable def c2688tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2688tlrl c2688tlrr
noncomputable def c2688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246732) c2688tll c2688tlr
noncomputable def c2688trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fdcc3f403fdc0ff700fd300f7c03d003f430fd
noncomputable def c2688trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff73ffd3fff7cffd03ff70ffd33ff43ffd
noncomputable def c2688trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c2688trll c2688trlr
noncomputable def c2688trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcc0cc303f3c0fff3fe0cffb33fe3cff83033
noncomputable def c2688trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfff33ff3cfff30ff303ffc0ff0c3fc33ff
noncomputable def c2688trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196863) c2688trrl c2688trrr
noncomputable def c2688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2688trl c2688trr
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2688t⟩
theorem c2688tlll_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tlll.values = true := by
  decide +kernel
theorem c2688tllr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tllr.values = true := by
  decide +kernel
theorem c2688tll_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2688tlll c2688tllr (by decide +kernel) c2688tlll_closed c2688tllr_closed
theorem c2688tlrl_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tlrl.values = true := by
  decide +kernel
theorem c2688tlrr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tlrr.values = true := by
  decide +kernel
theorem c2688tlr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2688tlrl c2688tlrr (by decide +kernel) c2688tlrl_closed c2688tlrr_closed
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246732) c2688tll c2688tlr (by decide +kernel) c2688tll_closed c2688tlr_closed
theorem c2688trll_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688trll.values = true := by
  decide +kernel
theorem c2688trlr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688trlr.values = true := by
  decide +kernel
theorem c2688trl_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c2688trll c2688trlr (by decide +kernel) c2688trll_closed c2688trlr_closed
theorem c2688trrl_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688trrl.values = true := by
  decide +kernel
theorem c2688trrr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688trrr.values = true := by
  decide +kernel
theorem c2688trr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196863) c2688trrl c2688trrr (by decide +kernel) c2688trrl_closed c2688trrr_closed
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2688trl c2688trr (by decide +kernel) c2688trl_closed c2688trr_closed
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 2) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 20515317297
noncomputable def c2689tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff00c330f3f003fc03ff03c3c003f0000c0f0300c3c033f0
noncomputable def c2689tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd0cff400f103fc430fd03f303fcc00f3033cc3cf30ffcc
noncomputable def c2689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c2689tll c2689tlr
noncomputable def c2689trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ff0c3fcf03f003fcc0ff0fff8c03f0fff4303e0cffbc03f
noncomputable def c2689trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffccffff3ffc3fff0cffcf3ff00ffcc3fff0ffc0fff
noncomputable def c2689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c2689trl c2689trr
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2689t⟩
theorem c2689tll_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tll.values = true := by
  decide +kernel
theorem c2689tlr_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tlr.values = true := by
  decide +kernel
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c2689tll c2689tlr (by decide +kernel) c2689tll_closed c2689tlr_closed
theorem c2689trl_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689trl.values = true := by
  decide +kernel
theorem c2689trr_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689trr.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c2689trl c2689trr (by decide +kernel) c2689trl_closed c2689trr_closed
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 20963317357
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f4c3e330c0f100c3c30333033d
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 21219317357
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c4c3df0f4ccc00c3c30f033ccc
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3ccc3efcf4cfdf3f7c33
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 21347317357
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f33cfcf330f8cfdf3f7c3e3cf40f10cf4ccc00c3c30f333f3d
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 21411317357
noncomputable def c2693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f4c3e33cc0f100c3c30333033d
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2693t⟩
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  decide +kernel
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 21667317357
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e0ff8cf303c433d00c3c303330cfd
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 20515637377
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13f33ccc0f33fccf030ff0ffc0cf000c3c30f3c0ccc
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3ffbc3ff3fc33e3cf83020ff4ffd30f8cfe
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 20517237377
noncomputable def c2696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f4cf13fc7fcc0f30fcc03c4cccffc3c0cf3c0030f0c0cf03fc3ccc
noncomputable def c2696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3ff3fbffe33fcf3ef0f833e0cc83fd3ff7ffd30fbf3e
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2696t⟩
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tl.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tr.values = true := by
  decide +kernel
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 20643317397
noncomputable def c2697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1f3300cc3330fccf033cf0ffc3f3000c3c3003c3f0c
noncomputable def c2697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f0c0ccfe3ff8c3e33f4ffd3cf8c3f
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2697t⟩
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  decide +kernel
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 21283317397
noncomputable def c2698tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc3c0cfc300f000c3c30fcc3cf0
noncomputable def c2698tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f13fc40f1f330fccff30cf1
noncomputable def c2698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2698tll c2698tlr
noncomputable def c2698trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffefcf8cfef3fbc3e3ff7ffd30f8f3e
noncomputable def c2698trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f0cccc3ff0fcf3f
noncomputable def c2698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2698trl c2698trr
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2698t⟩
theorem c2698tll_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tll.values = true := by
  decide +kernel
theorem c2698tlr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tlr.values = true := by
  decide +kernel
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2698tll c2698tlr (by decide +kernel) c2698tll_closed c2698tlr_closed
theorem c2698trl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698trl.values = true := by
  decide +kernel
theorem c2698trr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698trr.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2698trl c2698trr (by decide +kernel) c2698trl_closed c2698trr_closed
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 21091317457
noncomputable def c2699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30f8cfdf3f7c0330f7cfc03c40fc00c3c3033f3c3d
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2699t⟩
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  decide +kernel
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 21731317457
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc3e33f7cfdf0cc0f13ff3ffcf3f0030f0c0cfc0ff3c3d
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 20515317577
noncomputable def c2701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3e0ff80f100c3c3033f0cfd
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2701t⟩
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  decide +kernel
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 20643317597
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc7cfc0ff3ffcf0f00fc00c3c300fc0cfc
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3ff0fccff33f8ffe33f43fd30f83c3
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 21283317597
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ff83f33ff4c3e33fbc3f
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 23076757257
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x27c28000302e3f80346ec5fcb8015cfd000a000f296f3e00002810000000ca040fe00d1bb17f1e68b39b39798000e2c001e68b39b397f8000a98000000006000548000180016600038b0b3e0000281
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7f2e68b373f97c80005d7bcf8001a25c05c800058f2cf8001a25c0029a2cdcf016603459c8002800b9e67f2e002e7980fe459b7de0001166de59fcb8006fc6e3f9166df7b97980d1672
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1a268b00030000), (unpackWindows 11 3 5 0x179f0b3e71fc03f8fe5f97980b37f1e003c0028000), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 23076277397
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cfd3c33f0cf333cf0303033000c3c30fcc3c0c
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcffcff30ffc3f3cfccfe3ff8f3e0308c3e03f803f
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 23077877397
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1f330f0cfc33fcc30303f0ffc3f3000c3c30f3c3c0c
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cfcc3ff0fff3f3ff80fe33f8c3e3ff40f23cf803f
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 23076757457
noncomputable def c2707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbc0230f8cfe33f7c3103c4c3c00c3c30f0f3cfd
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2707t⟩
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  decide +kernel
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 23076757477
noncomputable def c2708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f8c3e03fbcfef3f40f133f4c3c00c3c30f0f3c02
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  decide +kernel
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 23078357477
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc3f33fc3fef0f8cfef3f8ffe
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 23651317497
noncomputable def c2710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc03f3f40f133f4c3c00c3c30f0f0c3e
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  decide +kernel
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 24291317497
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c4cfdf3f4cfc00c3c30f0f3cfc
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 23075637597
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40f103f4cfdf0f0cfc00c3c3030f0ffc
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0ff8c3f30f80fe33fbc3f
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 23076277597
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cfd3ff0cfcf3f3ffcf0f3cf0ffc033000c3c30fcc3f3c
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3fe3ff8f3e0f08c3e33fbc3f
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 23077237597
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbc3f30f8cfe0ff8cff
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 23077877597
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c300fc3cfc
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0fccff0ffc3fe0fc8c3e33f8ffe
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 24419317257
noncomputable def c2716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf3c403d03f43cc03c7c3000c30300330cf1
noncomputable def c2716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fcc0330fbc3e0f0c0ff
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  decide +kernel
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 24419317457
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4cf1f3c4c3d03f03fc00c3030f0c00f1
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0fc3f30fbc3ef00ccff
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 24483317217
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fcc3ff0fccff30f8cfd0ff40f100c3c3003f43c3
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 24547317497
noncomputable def c2719t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc03fe03f0cf03f003c430fd000c0f0300c3f0303e
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2719t⟩
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719t.values = true := by
  decide +kernel
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 24739317217
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdffc00f133f7f3000c3c300cc3cf0
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3cf83c3f0fccff
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 24803637217
noncomputable def c2721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40f1c3c403dccc4f3100c3c300cc7f31
noncomputable def c2721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2f3f73fd330b0fdccf4f3dfcf4cfd
noncomputable def c2721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2721tll c2721tlr
noncomputable def c2721trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ccc3ff08c3e300fcc3
noncomputable def c2721trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2721trl c2721trr
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2721t⟩
theorem c2721tll_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tll.values = true := by
  decide +kernel
theorem c2721tlr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tlr.values = true := by
  decide +kernel
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2721tll c2721tlr (by decide +kernel) c2721tll_closed c2721tlr_closed
theorem c2721trl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721trl.values = true := by
  decide +kernel
theorem c2721trr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721trr.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2721trl c2721trr (by decide +kernel) c2721trl_closed c2721trr_closed
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 24805237217
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cfdf3f7ffd03c4c3d00c3c300cc7c3d
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30fbc030f0ccff
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 24868277217
noncomputable def c2723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203c4cfd3ff7cf000c3c30fcc3ff0
noncomputable def c2723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3cf83c3f0fccff
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2723t⟩
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  decide +kernel
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 24870037217
noncomputable def c2724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203c4cfd3ff7cf000c3c30fcc3ff0
noncomputable def c2724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3cf83c3f0fccff
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2724t⟩
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tl.values = true := by
  decide +kernel
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tr.values = true := by
  decide +kernel
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 24870197217
noncomputable def c2725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8cfd3ff4332f3c3ff000c3c30fcc00f1
noncomputable def c2725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f30f8f3e0f0ccff
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2725t⟩
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  decide +kernel
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 25059317257
noncomputable def c2726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4c3e33f703dc3f7cfd03c4fccff30ccc00c3c30f3330f1
noncomputable def c2726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2726t⟩
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  decide +kernel
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 25059317457
noncomputable def c2727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf0f4cfdf3f4ffc00c3c3033f00f1
noncomputable def c2727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2727t⟩
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  decide +kernel
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 25123317217
noncomputable def c2728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcffd30f80f100c3c3033f43f3
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2728t⟩
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  decide +kernel
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
