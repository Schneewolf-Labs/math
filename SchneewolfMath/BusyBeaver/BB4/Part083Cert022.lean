import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c2575M : Machine 4 := unpackMachine4 14979119267
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c0df037032f0300310000c00f00000d
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00fcc3ff0ffcf330cfc3333cc3f3
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 14979135267
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33ffcf303c8cf30fccc3df0f7c0c0003c0000c7032
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 14979151267
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3cc0f233cc3f3c0c8c3df0f7c0c0003c0000c7c32
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 14979159267
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff3cfc3333cc3f3c0c8c3df0f7c0c0003c0000c40f2
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 14979199267
noncomputable def c2579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fc3f333cfcf3f0ff03230f7c3df030000f000c0c00c40f2
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2579t⟩
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  decide +kernel
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 14979047287
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fcf033fc0cc03f3003cbc03300000f00c000c73033
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 14979047327
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fcfc0c000000c3030031
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 14979095347
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fcc031000000cf030c0d
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 14979103347
noncomputable def c2583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fcc00d0003c0c00c4c0d
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2583t⟩
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  decide +kernel
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 14979175347
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3d03c83f303300310003c0cfc30331
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 14979183347
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8f3d03f43f20fc7fcc00c7f0c0003c0cf330c3d
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 14985447367
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4031c0c40f1f330fcc0003c0c3333fcc
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcf0e0fcccff3fc8c0e03c8cf20fc830e
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 14991847367
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc30ffcc0ccf033fc0cc300ecc038003100000f00c003c8c033
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 15020647367
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e0fcfc320003c0c00c40f2
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 15023847367
noncomputable def c2589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0fbc330fcc0f20003c0c00c4c3e
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2589t⟩
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  decide +kernel
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 15036647367
noncomputable def c2590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff03f8c3e3cf83f303cbfcc00c7f0c0003c0cf3303f2
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2590t⟩
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  decide +kernel
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 14979095387
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df030031003400c0000c00f000c0c
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff00fcc3ff0ffc3303c803330cc3f3
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 14979103387
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0f20fccc3f00c400d0003c00f030c0d
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 14979175387
noncomputable def c2593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c3df3300cc3330031f030cc0f303f000003c000303f0c
noncomputable def c2593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3f33fc33f30ffc3f3cfc33333cff3d0cf4f3d03c83f3
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  decide +kernel
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 14979183387
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf303fc00003c00fc03c0c
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff03c83f230f4f3d03f43f3
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 14979095427
noncomputable def c2595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f333ffc0d0034c0d03c8c3cf0f3c000000c0000f0031
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2595t⟩
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  decide +kernel
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 14979103427
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc0d03c83f300c400d0003c00f0f0c0d
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 14979175427
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f333ffc3d00c4c3d03c80fc33f0c3c0003c00f0f3cfc
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 14979183427
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3df3f3ffc0003c00f0f0031
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333ffffdf3f43fd3ff40f2
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 14982247447
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03cb3031c00c43031fc0c4f03cfc0f3003c00000003cf00f00031
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fffc3fff3f3f0fccf3f30c3fff0ce00fcfc0ce0033b00ce3c33b03f3
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 2) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 14998247447
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf1ffcc4f0f1030c40031fc0c7fc310fcf0333c03cf0f03c000000f003f0f0ff3c
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff00fcc30ff0ff3833ce03f38ffce3c33bfff1003c83ff13cfc7f3f13ffc4fcce
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 15014247447
noncomputable def c2601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33fbcfe0fcfc310003c3c00c40f2
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2601t⟩
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  decide +kernel
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 15020647447
noncomputable def c2602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfe0fcfc3203c80310003c3cf0c7c3e
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2602t⟩
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  decide +kernel
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 14979047467
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333ffc320003c3c00c40f2
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 14979047487
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0cc3f300c4000f0f00f2
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 14979047527
noncomputable def c2605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0cc7ffc00c40f20ff0cfcf3f3c3c00003c0fcf0ffc
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2605t⟩
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  decide +kernel
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 14979095547
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff03c8ccd3f343f200c7cfcfff033c0003c3cfcf00f1
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 14979103547
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33340f20fcc0310003c3cfcf030d
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 14979175547
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc8ffd03c83f30fc7ffc00c7cfc0003c3c0ff0cfd
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 14979183547
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc8ffd03c83f333f40310fc7cfc0003c3cfff03fd
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 14982247567
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc03f30fc000303cf0f0cfc
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcfce0fcccff3fc8cce03c8cf20fc83ce
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 14998247567
noncomputable def c2611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c8cce0fcff3c0003c3c0cf0031
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2611t⟩
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  decide +kernel
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 15014247567
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff33f83f300c4000f0f00f2
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 15020647567
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccfef3f83f3f0c80f20003c3c00c7c3e
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 15030247567
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe0fc8cfe0fcfffc00c7cfc0003c3c0ff00f2
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 15036647567
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe33f83fe0fcc03103cbcfc0003c3cfff03f2
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 15039847567
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff3ff8cfe0ff83f300c4ffcfff0cfc0003c3cf3f00f2
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 14979047587
noncomputable def c2617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfcccff00c4000f0f00f2
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2617t⟩
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  decide +kernel
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 16268655207
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0fc30ff303cc30cecc33803f3003c8f00dc00c8003100003c0003c0c4c00e
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 2) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 16271855207
noncomputable def c2619tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00dcc0c4f031fc0c7003100003c000000c43031
noncomputable def c2619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cec0338c0cef033bc0f2003cb00f2303c800ce
noncomputable def c2619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2619tll c2619tlr
noncomputable def c2619trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f3f0fcc33f3ccfcf03f33c33bf0ce00fccc3f3
noncomputable def c2619trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ff30ff3c3ffc03f000ff003f300fc30ff
noncomputable def c2619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c2619trl c2619trr
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2619t⟩
theorem c2619tll_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tll.values = true := by
  decide +kernel
theorem c2619tlr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tlr.values = true := by
  decide +kernel
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2619tll c2619tlr (by decide +kernel) c2619tll_closed c2619tlr_closed
theorem c2619trl_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619trl.values = true := by
  decide +kernel
theorem c2619trr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619trr.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c2619trl c2619trr (by decide +kernel) c2619trl_closed c2619trr_closed
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 16281455207
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c433103030c00003000cc00031
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcccef3383f3fc340f2f03430d3c340ce
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 16284655207
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c034fc0d3c0c4fc313ccc7c0c0f3303cc0000003c000f0c000031
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fc03f30c0fc3c3f0c3383cce030c800f200c3800f3
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 2) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 16297455207
noncomputable def c2622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f333fccfe03c80fef3fbc313034031000300030c7c0d
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2622t⟩
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  decide +kernel
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 16300655207
noncomputable def c2623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc3f333fccfef0f80fef3f80f2f037c3230c4000c000031f0c4c3e
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2623t⟩
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  decide +kernel
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 16303855207
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0fcccfef3f8c3f03cbc31f034031000300030c40fe
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 16259063207
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbccd03cb0f2c037c0d0000031c0c4ccd
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffffcccff0fcf3f33fcfcff
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 16259079207
noncomputable def c2626t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fcf033fc0cc03f3003cbc0330000000313c0373033
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2626t⟩
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 2) c2626t.values = true := by
  decide +kernel
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 16259095247
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f1f0340f1c3c43f13c300310000c0c0c33031
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcff20fcccff03c8cf2f334fcdff343f2
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 16259095287
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc30ffcc0ccf033fc0ccf00d003cb300c00000300c000c4c033
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 2) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 16259095327
noncomputable def c2629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fcc031000000c3033c0d
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2629t⟩
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  decide +kernel
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 16259095347
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fcc00d0000c0c00c7c0d
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 16259095427
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccff3037c0d03c8c3c00c7c000000c0000f000d
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 16259095467
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fcfc0d0000c3c00c7c32
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 16259095487
noncomputable def c2633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03cbc330fcc0310000c3cf0f3c0d
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2633t⟩
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  decide +kernel
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 16259095527
noncomputable def c2634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccffff37f0df3340f20cc40fc00c4c3c00003c03cf3c0d
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2634t⟩
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  decide +kernel
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 16259095547
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0cd03c83f300c7c0d000030030f3f0d
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 16259103207
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fccc0d00000310037c0d
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 16259135207
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fccc3d0003c0000c7c3d
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 16259151207
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333ffc320000031f0f40f2
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 16259159207
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0cc3f3f0f400000c40f2
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 16259175227
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdc0c7c3dff333cc3f30031f3330cc333300c000000c03303cc
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff3fcc3f3cfcccf203cb0f2f3cbff3
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 16259175247
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcccfffcf433dccf40f2c0f40310cc4cc000000c03333c3d
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 16259175327
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfffcf40f20fcc031000030c3333c3d
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 16259175347
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f333fc33dfcf40f200c433100000c03333c3d
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 16259175427
noncomputable def c2644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f333ffc3d00c4c3d03c80fc33f0c3c0003c00f0f3cfc
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2644t⟩
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  decide +kernel
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 16259175447
noncomputable def c2645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff03c83f300c400033f3c3d
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2645t⟩
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  decide +kernel
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 16259175527
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfffff7f3df3f40f20cc4ffc00c4cfc00003c00ff3c3d
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 16259175547
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfffff7cfd0ff40f2f0f40310cc4cfc00003c03ff3f3d
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 16259175587
noncomputable def c2648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff03c8ffdfff43f333f4031f0f43fc0000cfc3ff3cfd
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2648t⟩
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  decide +kernel
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 16259183207
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcbffd03c83f30ff4cfdf3f43f10000031f0f4ffd
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 16259199207
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfcccfff0f400000c40f2
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 17542247247
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2f03b0f2f0c40f233c8031c0c400c0003000c030c31
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfccec338cce0fcfff3
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 17542247447
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2f03b0f2f0c40f233c8031c0c403c0003000c0f0c31
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfccec338cce0fcfff3
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 17545455207
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338cf2f3cbc0ec0340f20000031c0c70f2
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffffcccff0fcf3f33fcfcff
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 17545535207
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2f0380f2c3c8cf2c0c403d0000c0000c703d
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff3fcfff3f3383f3cfcccff
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 17558247227
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f333fff0e03cbc0e0338c0c00c43000003000cc00c31
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 17558247327
noncomputable def c2656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc0e0fcc031000000c30300f2
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2656t⟩
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  decide +kernel
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 17558247367
noncomputable def c2657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc0e0fcc0f20000c0c00c400e
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2657t⟩
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  decide +kernel
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 17558247447
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7c31fcc4cf10cf0f3c000030030f0031
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcfceff383f3333bcce03cbc0efc383ce
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 17558247527
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff33bc0efc3bfce0cc40fc00c4c3c00003c03cf00f2
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 17558247567
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fff0e03383f300c40f2000030030f3c0e
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 17574271207
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff3cfc3e33cc3f3f0cbc0dc0c80310003c0030340f2
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 17574279207
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30c3fcf033f00cf3033fc0cff00d003c8003100003f0003c034f03e
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 17574303207
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0f2f0f83f30034c0d0003c0000c7c0d
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 17574311207
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323037c0d00c80310000c00f00000d
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fc0f300f8c3ef0f83f3
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 17574319207
noncomputable def c2665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c32f0c8c0d0003c0000c7c0d
noncomputable def c2665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff0f83f300ffc3f
noncomputable def c2665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2665tl c2665tr
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2665t⟩
theorem c2665tl_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tl.values = true := by
  decide +kernel
theorem c2665tr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tr.values = true := by
  decide +kernel
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2665tl c2665tr (by decide +kernel) c2665tl_closed c2665tr_closed
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 17574335207
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03cbc3e0fccc3d0003c0000c7c3d
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 17574351207
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc0f2f0f83f330f7c3d0003c0000c7c32
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 17574359207
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3ef0cc3f330f7c3d0003c0000c40f2
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 17574399207
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0f83f303ffc3d03c80310003c0030f4c3e
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 17577455207
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcccff33fbc3e03fbcfef037c313034031000300030c40f2
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 17577535207
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccfff0f8cfef3f8c3df0f40310003c00f0c40f2
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 17590247227
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2c0c40f2ff333cc3f30031f3330cc333300c000000c03303cc
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff3fcc3f3cfcccfef3cbc3ef3fbff3
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 17590247327
noncomputable def c2673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0fbf3e0fcc031000030c33300f2
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2673t⟩
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  decide +kernel
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 17590247367
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f333ffc3e0cfbf3e00c433100000c033300f2
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 17590247527
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccfff3fbc3efcfbffe0cc4ffc00c4cfc00003c00ff00f2
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 17590247567
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ffbf3ef3fbffe03c80310cc4cfc00003c03ff3c3e
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 21379079247
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fc0f20fcc03f00c433100000c00f300cd
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 21379135247
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc4c03103cc4c3f10fc3003cc000000fc00c0300031
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc30ff0f3fc03ff033c83ff2033f400f20c3c803f3
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 2) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 21391847267
noncomputable def c2679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fc0ce0fcc03f00c433100000c00f300f2
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2679t⟩
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  decide +kernel
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 21420647267
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fe0fcfc3200003cc00c40f2
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 21379047387
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300c433103c83cc00000c03330fcc
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc33f0fccff3f0fff3f
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 21379063427
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc4031c0c4ffcf3f03fcfff3f3cff03c3cf300000f003f000f00cfc
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc3f33fcbff233fccf2fc340f2f0370f1cfc4c0d3c37cf2
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 21379095427
noncomputable def c2683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff03c83f330340310037c0d33f0c3cf0f3c000000c0000f03fc
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2683t⟩
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  decide +kernel
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 21379103427
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccff3037c0d03c83fc00c7c3c0003c0033f000d
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 21379119427
noncomputable def c2685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc3cf3f3c03f3cc030f3f000003c000303c3c
noncomputable def c2685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff0fcc03f30fcf0dfc34c0d00c4331f0340f2
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2685t⟩
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tl.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tr.values = true := by
  decide +kernel
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 21379151427
noncomputable def c2686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc3f333ffc3230f7c3d03cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2686t⟩
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  decide +kernel
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 21379175427
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcccfff0f403130f40f2f3f00fc33f0c3c0003c00f0f03fc
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 21379183427
noncomputable def c2688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff003133f3cfc0003c00f0f03fc
noncomputable def c2688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0f20fc83f30ff4ffd03f4cfdf3f7ffd
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2688t⟩
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tl.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tr.values = true := by
  decide +kernel
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 21379199427
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fcfff0fcc0ff33fcf3dfcf4c3d00c4331f0f40f2
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 21379063447
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd3c337003130037c00d3cff3f3fc0000003fc0cff00031
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff3f30c3fcf0ff00fcc33f3003c8c0f2f03c8f3f3
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 21379079447
noncomputable def c2691tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333fcf0ff033fcc0ff3c0fc00ff0c3fcc03f3f0c0003f330c00000030c03c300c0fc
noncomputable def c2691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc3430cdccc37c30d0cc34f30dc0c37300d00c370031fcff000310c034c30d
noncomputable def c2691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c2691tll c2691tlr
noncomputable def c2691trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3303cfc0f3003ccf033fc0cf00f3300ccc0f2f03c800f23c337f0cdc03cb3033
noncomputable def c2691trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff0c3fc303fcc0ff30ff300fcf3f3fcfcc33f330fcfc3f3ccfcfc03f
noncomputable def c2691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c2691trl c2691trr
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2691t⟩
theorem c2691tll_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tll.values = true := by
  decide +kernel
theorem c2691tlr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tlr.values = true := by
  decide +kernel
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c2691tll c2691tlr (by decide +kernel) c2691tll_closed c2691tlr_closed
theorem c2691trl_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691trl.values = true := by
  decide +kernel
theorem c2691trr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691trr.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c2691trl c2691trr (by decide +kernel) c2691trl_closed c2691trr_closed
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 21414247467
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfe03c8cfe0fcfffc00c43fc0003c3c3ff3c32
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 21420647467
noncomputable def c2693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0f8cfe0fcc031f0c8ffc00003fcfff00f2
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2693t⟩
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  decide +kernel
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 22659055287
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff00fc3f20fcc0ff0f340f10fc43cc00000cc00c40f2
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 22659119207
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f340f20fc8ccd000003103c43cd
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc33f0fccff3f0fff3f
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 22659135227
noncomputable def c2696tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x96f8002a4d37c90000528972c002a4d01be35f5914000000004037c9000050806f8000a4539690000528
noncomputable def c2696tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5a556bf95396929afe54df24a6bf952d2e3eadb3c96f8d7d64d2d2e014db3ce4b80536cf392e3eadb3c
noncomputable def c2696tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2597169617204) c2696tlll c2696tllr
noncomputable def c2696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6f80029b277c955b9dc5972c0029b277c929b9dc5000152e769796929b9dc5e5a556e771400035f5281e4b6fab79900000002281e4b6053799000d8045e640036fa97992d2d814de64b4b6fab799000008b9da5
noncomputable def c2696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3833616596564) c2696tll c2696tlr
noncomputable def c2696trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x229d20ed2dbead7f2e4b6fab5fcb92d814d7f200360535fcad2d814d7f20036fab5fcad2e3ead7dab4b80535f6b92e014d7da00000114e0a5cb35f56c906f8d7d5b265be35f56c90000fa94e0b92e3ead7da
noncomputable def c2696trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdf2556be3cf7c929af8f3e5a556be3cf7c955afaef000156bebbf96955afaefe5a4a6be3cf96929afaefe4a2fab72fc00029afaefe4a205372fc0048045c9f0012fa9727ed28814dcbfb4a2fab72ff7c929afaef
noncomputable def c2696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88765571) c2696trl c2696trr
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2593623418569) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1afad5af535efab40a6800a7d4a01140010000), (unpackWindows 11 3 5 0x12df01be725cb4b9c96ed2d801b972dbe4b9690000), c2696t⟩
theorem c2696tlll_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tlll.values = true := by
  decide +kernel
theorem c2696tllr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tllr.values = true := by
  decide +kernel
theorem c2696tll_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2597169617204) c2696tlll c2696tllr (by decide +kernel) c2696tlll_closed c2696tllr_closed
theorem c2696tlr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tlr.values = true := by
  decide +kernel
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3833616596564) c2696tll c2696tlr (by decide +kernel) c2696tll_closed c2696tlr_closed
theorem c2696trl_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696trl.values = true := by
  decide +kernel
theorem c2696trr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696trr.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88765571) c2696trl c2696trr (by decide +kernel) c2696trl_closed c2696trr_closed
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2593623418569) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 22659135247
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff00ff400f200fcc00310000330000c330c03d
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 22659135447
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fd03c83f300c4c3d0003c0033f3c3d
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
