import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2577M : Machine 4 := unpackMachine4 22511027217
noncomputable def c2577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff2fff433233cbcfd0ff40c100c3c3033f4ffd
noncomputable def c2577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ffbc33
noncomputable def c2577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2577tl c2577tr
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577tl_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tl.values = true := by
  decide +kernel
theorem c2577tr_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577tr.values = true := by
  decide +kernel
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2577tl c2577tr (by decide +kernel) c2577tl_closed c2577tr_closed
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 23791027217
noncomputable def c2578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc3333cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2578t⟩
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  decide +kernel
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 4591035217
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320cc8cfdf3f40c100c3c30c307032
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cc0f0f3f3cf03fb0fe33cbcf2f0fbc33
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 16111035217
noncomputable def c2580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fbc330fffcfd0cc80c100c3c3033f4cf2
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2580t⟩
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  decide +kernel
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 17391035217
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffc3333fbcfef0fccf2f0c833233f4030f0c00c1f3f7c3e
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 18671035217
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff33cbcfd0cc80c100c3c3033f7c3e
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 23791035217
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33f8cf20fc8ff233f7cfd00c3c300304332
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f0ff8ffefff8cff
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 814883217
noncomputable def c2584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ef0f833200c3c010304cf2
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2584t⟩
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  decide +kernel
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 878883217
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3333cbc3ef0c80300304332
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 942883217
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0fbc330cc80300304cf2
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 1070883237
noncomputable def c2587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3333c8f32fccbcf20cc80c1c304ccc00c300cf333332
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2587t⟩
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 1) c2587t.values = true := by
  decide +kernel
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 1070891257
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3333c8f32fccbcf20ccb0c1c037ccc00c0ccc0307332
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 1070899257
noncomputable def c2589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c30700d00c800100c0cccf3300c1
noncomputable def c2589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2589t⟩
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tl.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589tr.values = true := by
  decide +kernel
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 1) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 1070907257
noncomputable def c2590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb00d00c80c100c0cccf3330c1
noncomputable def c2590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2590t⟩
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  decide +kernel
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 1070931257
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c1ff300c1f333f0c3330fcc0c30f30fcc3c3000c0c300cc0f0c
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cff33f0f8cf2f3cbf3e3ccbccd0ccb0cdcc340cd3337f32
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 1070939257
noncomputable def c2592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc037c01030400df33000100c00cc3330c01
noncomputable def c2592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330fbc3e30cccf230cbc320cc803e
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tl.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tr.values = true := by
  decide +kernel
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 1070947257
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfc320cc8cf2030700d00c0cccf330c32
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 1070971257
noncomputable def c2594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c303033001
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf2f3cbc3eccc8f3230cbc320ccbf32
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2594t⟩
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tl.values = true := by
  decide +kernel
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 1070979257
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40c1c30403d3333ccc00c00ccc330c01
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf03ef0f8c3333cbcf2ccc8f32fcc803e
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 1) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 1070987257
noncomputable def c2596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcf2f0fbf32ccc8f3233cbc32c0f4c3203040303333cccc304332
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2596t⟩
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  decide +kernel
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 1070995257
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03070c100f4ccc00c00ccc333ccc
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cccf2ccc8f32fccbcf2
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 1071027257
noncomputable def c2598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf2f3cbc3e030703d00c0cccf330332
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  decide +kernel
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 1070883277
noncomputable def c2599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203070c10cc8ccc00c00ccc333ccc
noncomputable def c2599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03efcc8cf2f3cb03e
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2599t⟩
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  decide +kernel
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 2350883297
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cf00ff3cbf3233cbc3ecccb0c10ccbccc00c0ccc0304f32
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 3630883297
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c304032c0c800100c0cccf3300c1
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3cbc3ef0cff320ccb3323cc8cf2
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 1) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 10030883297
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc010304032f33000100c00cc3330c01
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30cfc33003cc3e0cc8cf200fbc3e
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 1) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 12590883297
noncomputable def c2603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304fccff30ccc00c00f00333ccc
noncomputable def c2603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfefffbc3e0cc8cf23fcbf3e
noncomputable def c2603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2603tll c2603tlr
noncomputable def c2603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03fcf3f0ccf33fccfff3
noncomputable def c2603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccfcf3ff0f0c3f30f3c3f0cf
noncomputable def c2603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2603trl c2603trr
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603tll_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tll.values = true := by
  decide +kernel
theorem c2603tlr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tlr.values = true := by
  decide +kernel
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2603tll c2603tlr (by decide +kernel) c2603tll_closed c2603tlr_closed
theorem c2603trl_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trl.values = true := by
  decide +kernel
theorem c2603trr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603trr.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2603trl c2603trr (by decide +kernel) c2603trl_closed c2603trr_closed
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 16430883297
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc80c1c3043323333ccc00c00ccc330c01
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc33f0cc03f00fb03efcc8cf2f3cbc3e
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 25390883297
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffef0fbcfe33c83c10cc8ff2ff303cc3f30ccc00c03f0f3300c1
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff3c0fc3f333cfcf33fcc0ff
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 1) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 1070883337
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c83cf23ff3000c100cc8f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333f0f8f33e3fcfbf333
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 1070899357
noncomputable def c2607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3cbc3efcc83323cc8cf23c370c10c37ccc00c0ccc0307f0d
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2607t⟩
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  decide +kernel
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 1070907357
noncomputable def c2608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb30d3c37f0d03070c100c0cccf33030d
noncomputable def c2608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3c8c3ef0fb0f23ccbf3203c8cf2
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2608t⟩
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  decide +kernel
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 1070931357
noncomputable def c2609tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0xd6e6baa94007aa858d2584025e4c35b7aeaa5073402542c0000000c00001640300000518387073567542c
noncomputable def c2609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x6e525eba1401dd518351cdbaaa1b400285901d000003100400100c40100060e100401c951835
noncomputable def c2609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 161170908852) c2609tll c2609tlr
noncomputable def c2609trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x735461b3a007403344801d838d129610004c98735640b0e0000c41c08000e107021cd0002c3801c00cd12
noncomputable def c2609trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x86daa88d6e14c00090334ba16750e58685ad766e559d8548d6c95256235b7549588d2c000903
noncomputable def c2609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 118447300946) c2609trl c2609trr
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 118484479621) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 6 0x9ae7aebaaaa88e6a2325e59d518a1675425459060e009403003000), (unpackWindows 6 2 6 0x6e596135b1cd007000), c2609t⟩
theorem c2609tll_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tll.values = true := by
  decide +kernel
theorem c2609tlr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tlr.values = true := by
  decide +kernel
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 161170908852) c2609tll c2609tlr (by decide +kernel) c2609tll_closed c2609tlr_closed
theorem c2609trl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609trl.values = true := by
  decide +kernel
theorem c2609trr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609trr.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 118447300946) c2609trl c2609trr (by decide +kernel) c2609trl_closed c2609trr_closed
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 118484479621) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 1070939357
noncomputable def c2610tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf294a4f4003813493d00009a4a475f1881349358c6204d24d40004a52201000149488063168009a5c000000006000778009a2c0000000c8040004a5291d
noncomputable def c2610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2318a69294500000190e0a318d2529453be29a4a515f18a69294501df494a514ef8d2529453be3294a515f18ca529458c63294a515f18d252945
noncomputable def c2610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32155969861) c2610tll c2610tlr
noncomputable def c2610trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3be3494a329f18d2528ca7c63294a32a318ca528ca01df494a32a3168000ba601df294a328003ca5279201de00016380038003792000f4949e48ef8ca528ca
noncomputable def c2610trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef580004838b6e000120e31881348ca7c620025b4a31880096d28c629a4a328ef881348ca01de9a4a328ef8a6928ca7c629a4a329f1881348ca
noncomputable def c2610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411844675786) c2610trl c2610trr
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77874050) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4d1349525294a400240018000), (unpackWindows 7 3 5 0x118c5f189df101df18b40038000), c2610t⟩
theorem c2610tll_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tll.values = true := by
  decide +kernel
theorem c2610tlr_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tlr.values = true := by
  decide +kernel
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32155969861) c2610tll c2610tlr (by decide +kernel) c2610tll_closed c2610tlr_closed
theorem c2610trl_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610trl.values = true := by
  decide +kernel
theorem c2610trr_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610trr.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411844675786) c2610trl c2610trr (by decide +kernel) c2610trl_closed c2610trr_closed
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77874050) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 1070947357
noncomputable def c2611tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc8040006aba2013cda97bf5d0f16bdefd743cdaf7bf5d0f16812fd743cda04bf5d00002755d64000000006000788009d2c000efd57590f16a5efd74
noncomputable def c2611tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfaaea2480002756c9e00015d58e08078800058e000e000e248003813ab4500000190e08078bdfab3501e297eacd4079a5fab3501e6f7eacd40005744382
noncomputable def c2611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 111913757) c2611tll c2611tlr
noncomputable def c2611trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e2fd55ba8079bf556ea000faaea768078a7556ea01e69d55ba8f36a5faed63c5af7ebb58f36813aed6000efd5b338f16813aed63c5a97ebb58f36bdfaed6
noncomputable def c2611trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22debdef7eb9b7af7bdfae6de812f7eb8b7a97bdfae6dea5ef7eb8b7a0025fae6de80097eb003204eab6c07ca5faadb01f2f7eab6e2de812f7eb
noncomputable def c2611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036563514499) c2611trl c2611trr
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005939910) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd574f7e92fd013a7eaa9d55ef7a5ef025e00240018000), (unpackWindows 6 3 5 0x7980f13cda78b40038000), c2611t⟩
theorem c2611tll_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tll.values = true := by
  decide +kernel
theorem c2611tlr_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tlr.values = true := by
  decide +kernel
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 111913757) c2611tll c2611tlr (by decide +kernel) c2611tll_closed c2611tlr_closed
theorem c2611trl_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611trl.values = true := by
  decide +kernel
theorem c2611trr_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611trr.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036563514499) c2611trl c2611trr (by decide +kernel) c2611trl_closed c2611trr_closed
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005939910) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 1070971357
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccf2f0fbffd0ff4ffd0cc8f3d030433d333003033c3cf0f333f3d
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 1070987357
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc330cc8cf2f3c833d3cf7ccc00c0ccc0307f3d
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 12590883377
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf833e3cf8ff20cc8cf2f0f80c13f33fccf33003003c0ccc0f303c1
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03c00f303cf0f3fcccf3f3cfc33fff8033fccfff3
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 15150883377
noncomputable def c2615tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xed7bdefa5c000ed001efa5c000ed03defa5c000007bdefa4c00000025efa4c0000703defa4c000077bdefa4c3b77d7bdefc3c3b77d001efc3c3b77d03defc3c3b77d00000c3c00000000001803b77d00000c24000f100009a2c3b77d0000fc3c000070012fa4c
noncomputable def c2615tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xed03defdbe000ed0012fdbe000ed001efdbe0000703df49b600000025f499e000007bdf499e000077bdf49b6000f10000058e000004bdf4382000007bdf4382000000000320101dbb001efa7c01dbb03defa7c01dbb7bdefa7c00000000643820000700003892
noncomputable def c2615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32688996153980) c2615tll c2615tlr
noncomputable def c2615trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x1dbb03defebf01dbb0000febf01dbb001efebf01e2b0000048301dbb03df8ff601dbb7bdf8ff601dbb00009ebf01dbb00018ff6000ed03df4bee000ed7bdf4bee000077bdef6d200007001349c600007025ef6d20000703def6d2000ed001f4bee01dbb001f8ff6
noncomputable def c2615trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3b77f7bdef7e33b77f001ef7e33b77f03def7e33b77f000007e3000f37bdef7d301db77bdef7d33b77f0000f7e301db703def7d30001303def7d3000f303def7d3000f3001ef7d3000f3000097d301db70000f7d3000130012f7d301db7001ef7d3000137bdef7d3
noncomputable def c2615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32691074301631) c2615trl c2615trr
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1019985460670) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x7bdef03def025ef001ef0012f0000f000090000300000), (unpackWindows 5 4 5 0x1dbb000f1000ed0000700000), c2615t⟩
theorem c2615tll_closed : every (GhostNGram.checkLocal c2615M c2615S 3) c2615tll.values = true := by
  decide +kernel
theorem c2615tlr_closed : every (GhostNGram.checkLocal c2615M c2615S 3) c2615tlr.values = true := by
  decide +kernel
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 3) c2615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32688996153980) c2615tll c2615tlr (by decide +kernel) c2615tll_closed c2615tlr_closed
theorem c2615trl_closed : every (GhostNGram.checkLocal c2615M c2615S 3) c2615trl.values = true := by
  decide +kernel
theorem c2615trr_closed : every (GhostNGram.checkLocal c2615M c2615S 3) c2615trr.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 3) c2615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32691074301631) c2615trl c2615trr (by decide +kernel) c2615trl_closed c2615trr_closed
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 3) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1019985460670) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 25390883377
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ef0f833e33c83c10cc8ff2ff303cc3f30ccc00c03f0f3300c1
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3fcfcf30fcfc33f3fbffe33cfff3
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 2350883397
noncomputable def c2617tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c2617tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff04cc1f3043c13f33fccf3303cccf300c1
noncomputable def c2617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2617tll c2617tlr
noncomputable def c2617trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330ccfcfefff8c330cf8f3e33c8ff2f0fbf3e
noncomputable def c2617trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f3fcfff3fccccf3f3cfc0f
noncomputable def c2617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2617trl c2617trr
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617tll_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tll.values = true := by
  decide +kernel
theorem c2617tlr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tlr.values = true := by
  decide +kernel
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2617tll c2617tlr (by decide +kernel) c2617tll_closed c2617tlr_closed
theorem c2617trl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617trl.values = true := by
  decide +kernel
theorem c2617trr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617trr.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2617trl c2617trr (by decide +kernel) c2617trl_closed c2617trr_closed
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 3630883397
noncomputable def c2618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ff0f8cf2f3cbc333ccb0c10ccbccc00c0ccc0307f32
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  decide +kernel
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 4910883397
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb3323ccbf3203070c100c0cccf330332
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3fc3e33cbcf230fbc33
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 8750883397
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc833233c80c13f33fcc0f04ccc3c33f0c303003003c000cf033ccc
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30f303fc0f3c3fff3fccfcf300cff3ef3fbffef0cc00f
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 11310883397
noncomputable def c2621tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f33fcc0304ccc00c00f00333ccc
noncomputable def c2621tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fc8f3230cbc320ccbf32
noncomputable def c2621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2621tll c2621tlr
noncomputable def c2621trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fff8c33f0cff3e30fbc3e3cfbcfe
noncomputable def c2621trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0ffccfcf3ffcc30f
noncomputable def c2621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c2621trl c2621trr
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2621t⟩
theorem c2621tll_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tll.values = true := by
  decide +kernel
theorem c2621tlr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tlr.values = true := by
  decide +kernel
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2621tll c2621tlr (by decide +kernel) c2621tll_closed c2621tlr_closed
theorem c2621trl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621trl.values = true := by
  decide +kernel
theorem c2621trr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621trr.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c2621trl c2621trr (by decide +kernel) c2621trl_closed c2621trr_closed
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 12590883397
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbcfe3fc833233cbc3e0304fccff30ccc00c00f0f3303c1
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0ff03c30ffc3fff3003ff3300cfc33f3ccc0f
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 16430883397
noncomputable def c2623tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1448c80407980096513bd718c69b0077c631a6c0000000c8040002631a6c000118c69b00778009a2c000000006000004689180000e04c69b0003c631a6c
noncomputable def c2623tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de0001638077c68958e7af318c5944000006438200009190e08009c63165101e718c5944efba631651002698c5944079a6316517af298c5944efbc631651
noncomputable def c2623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2551387729) c2623tll c2623tlr
noncomputable def c2623trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x118d267cef5c634ca73bd6000120c0004634483000098d267c003c62cdce01df18b3778000262cdce000f448de48003812cdce000118b3738ef5c62cde6
noncomputable def c2623trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe04d26fc003c6349bf01f718c62cdebdc6318b33bf718c62cdebda6318b33bf698c62cc00da6318b301f600262cc00d81318b301f698c62cc00dc6318b3
noncomputable def c2623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32151653295) c2623trl c2623trr
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538322) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46348c6298c4098c6890013448c0018000), (unpackWindows 4 3 5 0x1de77ac0038000), c2623t⟩
theorem c2623tll_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tll.values = true := by
  decide +kernel
theorem c2623tlr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tlr.values = true := by
  decide +kernel
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2551387729) c2623tll c2623tlr (by decide +kernel) c2623tll_closed c2623tlr_closed
theorem c2623trl_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trl.values = true := by
  decide +kernel
theorem c2623trr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623trr.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32151653295) c2623trl c2623trr (by decide +kernel) c2623trl_closed c2623trr_closed
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 2) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538322) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 17710883397
noncomputable def c2624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff0fbc330cfc33233cbccc00c0ccc0307cf2
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  decide +kernel
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 18990883397
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbf3e33c83c10cc8ff2ff303cc3f30ccc00c00f0f3300c1
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f3fcccf3f3cc333fffbc33fccfff3
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 21550883397
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2f0f833203043c133cbccc3f300cc00c00f03333fcc
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcfff33f3cfc33f3fbffe0ccfff3
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 24110883397
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe3cfbf3e30f8cf23fcbc3e0ccbfcc0307ccc00c0ccc3f300f2
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3fffcff33f3cfffef3f8ffef0ccc3f
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 25390883397
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffefcfbcfe3fc833233cbc3e0304fccff30ccc00c03f0f3303c1
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cffff3f0ffcf3fccc0f30fccf3f
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 1070891437
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10334cfcf3f00c100f303c00c0c30f0c3c3c
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf2f3cbc3eccc8f323337ccd0ccbf32
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 1070899437
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340c1c30700d33f3cfc00c3c30f0f0001
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cff3233cbcf20ccb332c0c8c32f0c8f32
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 1070907437
noncomputable def c2631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c13334cfcf3f00c1f0f00fc00c3c3030f30fc
noncomputable def c2631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf03ef0f8c33fcc8cf20ccb3323ccbcf2
noncomputable def c2631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2631tl c2631tr
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2631t⟩
theorem c2631tl_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tl.values = true := by
  decide +kernel
theorem c2631tr_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631tr.values = true := by
  decide +kernel
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2631tl c2631tr (by decide +kernel) c2631tl_closed c2631tr_closed
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 1070931437
noncomputable def c2632tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f00ffc3fcf00cfc0f3f03c3c3f0f0000c3f03003cc0fcf0
noncomputable def c2632tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fcfc3f03f3c3fcf3ff3c3ccf3f33cfffc3f03c0ccf00f3c
noncomputable def c2632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c2632tll c2632tlr
noncomputable def c2632trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cd03f37f0cd0cf34f3cd003040cc1fcff0fffcffff0f0cd
noncomputable def c2632trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffccff3efc0cff3f30c3c83cf23ff37ffcd00cc8f03e
noncomputable def c2632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c2632trl c2632trr
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c2632t⟩
theorem c2632tll_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632tll.values = true := by
  decide +kernel
theorem c2632tlr_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632tlr.values = true := by
  decide +kernel
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c2632tll c2632tlr (by decide +kernel) c2632tll_closed c2632tlr_closed
theorem c2632trl_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632trl.values = true := by
  decide +kernel
theorem c2632trr_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632trr.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c2632trl c2632trr (by decide +kernel) c2632trl_closed c2632trr_closed
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 2) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 1070939437
noncomputable def c2633tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b25293d0001294a4740038d8c93d0001294880400000032010000c948804000319291d7c620026ab231a8000ba401de0026ab235b800018000000000601f5b80001803bea0002e923188009aac
noncomputable def c2633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2318ca529453be3294a515f18ca529458c62c94a514ef8b2529457c62c94a514077ca529458c62c64a514ef8b1929457c62c64a5163188d8c9453be23632515f188d8c94501dec64a514077b252945
noncomputable def c2633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017456957) c2633tll c2633tlr
noncomputable def c2633trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xef88d8c8ca7c6201b22ca318806c8b2000f2949e480038003792000ec949e4a31880038b201de0001638000006438200012910e08efa800365d7c6201b1956318806c6558c6a000d976318800058e
noncomputable def c2633trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x231580004838c63294a328ef580004833be3294a32a318b2528ca01df294a329f18ca528ca3be2c94a32a318b1928ca01dec94a328ef8b1928ca8c623632328077b1928ca7c62c64a329f18b2528ca
noncomputable def c2633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136894654666) c2633trl c2633trr
noncomputable def c2633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078480981) c2633tl c2633tr
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1294992931921b1801b00018000), (unpackWindows 8 3 5 0x8c6a77d6318be313be203bc0038000), c2633t⟩
theorem c2633tll_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tll.values = true := by
  decide +kernel
theorem c2633tlr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tlr.values = true := by
  decide +kernel
theorem c2633tl_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017456957) c2633tll c2633tlr (by decide +kernel) c2633tll_closed c2633tlr_closed
theorem c2633trl_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633trl.values = true := by
  decide +kernel
theorem c2633trr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633trr.values = true := by
  decide +kernel
theorem c2633tr_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136894654666) c2633trl c2633trr (by decide +kernel) c2633trl_closed c2633trr_closed
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 2) c2633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078480981) c2633tl c2633tr (by decide +kernel) c2633tl_closed c2633tr_closed
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 1070947437
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ffcfff00c133f3cfc00c3c30f0f03fc
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33e0cc8cf2f0f8f3e
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 1070971437
noncomputable def c2635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f3f433233cbcfc0307c3c00c3c3033f0cfd
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2635t⟩
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  decide +kernel
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 1070979437
noncomputable def c2636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fbc3e0cc8cfdf3f4cf20307cfcf007c3c00c3c3033f3c3d
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2636t⟩
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  decide +kernel
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 1070987437
noncomputable def c2637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f3f433233cbcfc0307c3c00c3c3033f0cfd
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2637t⟩
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  decide +kernel
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 1071011437
noncomputable def c2638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333cbc3ef3f40c133f43323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2638t⟩
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  decide +kernel
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 1070891457
noncomputable def c2639tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff00fc00c3030c0f30fc
noncomputable def c2639tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cc130370c1fff0c010304cc1
noncomputable def c2639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2639tll c2639tlr
noncomputable def c2639trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e33cbcf200f8f32f334332cccbf32
noncomputable def c2639trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3e0cfb33e3cf8c33
noncomputable def c2639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2639trl c2639trr
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2639t⟩
theorem c2639tll_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tll.values = true := by
  decide +kernel
theorem c2639tlr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tlr.values = true := by
  decide +kernel
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2639tll c2639tlr (by decide +kernel) c2639tll_closed c2639tlr_closed
theorem c2639trl_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639trl.values = true := by
  decide +kernel
theorem c2639trr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639trr.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2639trl c2639trr (by decide +kernel) c2639trl_closed c2639trr_closed
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 1070899457
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0c833233c80c1f037cfc00c0cfcc004c32
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 1070907457
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbc0dc0c80c100c0cfcf3f30c1
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 1070931457
noncomputable def c2642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cccf2f03433230fbcfcf007c3c00c0c3c33f00c1
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2642t⟩
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  decide +kernel
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 1070939457
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333cbc3ef0c803230c833230340c10037cfc00c0cfc0007c0d
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 1) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 1070947457
noncomputable def c2644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf230fbc3e0307c0d00c0cfcf3f0332
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2644t⟩
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  decide +kernel
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 1070971457
noncomputable def c2645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fbc3e0cc8cfdf3f4cf20307cfcf007c3c00c3c3033f3c3d
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2645t⟩
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  decide +kernel
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 1070979457
noncomputable def c2646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cc33233c8c3ef0040c100c0cfcf3f3c3d
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2646t⟩
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  decide +kernel
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 1070987457
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0307c3d00c0cfcf3f3c32
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 1070995457
noncomputable def c2648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f80c100c0cfcf3f3c3d
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2648t⟩
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  decide +kernel
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 1071011457
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f80c100c0cfcf3f3c3d
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 1070883477
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccf2f0f80c100c0cfcf3f0332
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 3630883497
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0cc8cf2f0f80c130cbcfc00c0cfcc007c32
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 12590883497
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3efcf8cf20f043323fc8ffcfff0cfc00c00f0f3f00c1
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3fcf3ffcfc33fff8033fccc00f
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 16430883497
noncomputable def c2653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fccf230fbc3ef0040c100c0cfcf3f0332
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  decide +kernel
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 25390883497
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff2f3f00c100c03f033f03c1
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 8750883537
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c13ff3cfc0ff3ffc03f0f3cfcf0c3c00c03f0f0f0cfc
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03fcf3ffcff0ff0cfcfefffbc3e33c8ff2fcfbf33
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 11310883537
noncomputable def c2656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff203043c10cc83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c2656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fcf3ffcfc0ff3fbffef0f8f3efcfbc33
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2656t⟩
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tl.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656tr.values = true := by
  decide +kernel
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 12590883537
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbc3e0cc80c10f04cf23ff3cfc0ff03f000c00f033f3ffc
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fffcff33f3cc033f3fbffef0cc00f
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 15150883537
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b6f59c48ade04d5b30f15a6adbbc3c577ab6ef000381359c400017ace6700788009aac00000000600000567318000009ace670078d5b7aac
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf15a6b37cf3c577acdf3c0038003892000f398e248f15800048300013190e08078800058e0000000c8040004e6320100000190e08078d67358e
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385777743564) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xab6edbd409adeb34d6759cef56a6ad0013398c0018000), (unpackWindows 4 3 5 0x1e278ac0038000), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385777743564) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 17710883537
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe33c8ff2f0fbffe
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 18990883537
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13ff3ffc0307cfc00c03f033f03fc
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe33c8ff2f0fbffe
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 21550883537
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13ff3ffc0307cfc00c03f033f03fc
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe33c8ff2f0fbffe
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 24110883537
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff3f8ffe3fcbc3e33fbffe
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 25390883537
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f0fbcfefffbc3f
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 1070899557
noncomputable def c2664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd03370cd0f340c1c307cfc00c0cfc000400d
noncomputable def c2664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33fcc8cf2f3c8332ccc8c3200cb032f0c8f32
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2664t⟩
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tl.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664tr.values = true := by
  decide +kernel
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 1070931557
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcff033fcfccf03e0c3c83cf23fcf83fcd0330433cd3fff0003003cf0f0fc003040332
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 2) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 1070971557
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfffd0cc8cf203043fd00c0cfcf3f0ffd
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 1070979557
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3ef0f83323ff7ffd33cbcfdf0f4cfdf00403033f3cfc03043fd
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 12590883577
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffbcfe0ffbc3e33c8ff2fcf83c1fff00c1f3f003003c0cfc3ff0332
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3c30f3c3cccf303fff3003ff3300cfc33f3cfc0f
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 25390883577
noncomputable def c2669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef3f833233c8ff2f3f00c100c03f033f03c1
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f3ffbffef0cccff
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tl.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 2350883597
noncomputable def c2670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3f0cfcf3f303c00c30300fc00fc
noncomputable def c2670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83c10cc8cc13ff3ffc0307cc1
noncomputable def c2670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2670tll c2670tlr
noncomputable def c2670trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cfffef0cff3ef0f833e3cfbcfe
noncomputable def c2670trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3fc0f0fccff3ffcfccf
noncomputable def c2670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2670trl c2670trr
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670tll_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tll.values = true := by
  decide +kernel
theorem c2670tlr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tlr.values = true := by
  decide +kernel
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2670tll c2670tlr (by decide +kernel) c2670tll_closed c2670tlr_closed
theorem c2670trl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670trl.values = true := by
  decide +kernel
theorem c2670trr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670trr.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2670trl c2670trr (by decide +kernel) c2670trl_closed c2670trr_closed
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 4910883597
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c833203070c100c0cfcf3f3032
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cc0f0f3f3cf03fb0fe33cbcf2f0fbc33
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 8750883597
noncomputable def c2672tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c00c03300fc3c3c
noncomputable def c2672tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc833233c80c1f3f0ffcfff03c1
noncomputable def c2672tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2672tll c2672tlr
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccffc3c0cff33fff303cfcf3f0cff3ef3fbffefccfc0f
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tll_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tll.values = true := by
  decide +kernel
theorem c2672tlr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tlr.values = true := by
  decide +kernel
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2672tll c2672tlr (by decide +kernel) c2672tll_closed c2672tlr_closed
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 11310883597
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e30fbc3e33c83c10cc8ff2fff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fff3f03c3cf0fcccf3f3cfffefcfbcfef0ccff3
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 12590883597
noncomputable def c2674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffefcfbcfe3fc833233cbc3e0304ffcfff0cfc00c00f0f3f03c1
noncomputable def c2674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffc3c30f3c3fccf303fff3003ff33f0cc333f3cfc0f
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2674t⟩
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tl.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674tr.values = true := by
  decide +kernel
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 15150883597
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3ef0cc3ff030433200c0cfcf3f0cf2
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 17710883597
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cccfef3fbc3f33cbc320ccbcfc00c0cfc0307c3e
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 18990883597
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0f833233cbcfc00c0cfc0307c33
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 21550883597
noncomputable def c2678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233cbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c2678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cc3f3f0fbcfefffbc3f
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2678t⟩
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  decide +kernel
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 24110883597
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f83f23fcbc3e030433200c0cfcf3f0cf2
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0cfc3f0ff8ffefff8cff
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 25390883597
noncomputable def c2680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f833233c8ff2f3f00c100c03f033f03c1
noncomputable def c2680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2680t⟩
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  decide +kernel
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 1134891237
noncomputable def c2681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3333c8f32fccbcf20cc8ccdf3340c100c300cc307332
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2681t⟩
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  decide +kernel
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 1134891257
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00c80c100c300c00070c1
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 1134891277
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbccd00cb0c100c300c0304ccd
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 1134891297
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f803333c8f32fccbcf20cc8ccdf3340c100c300cc307332
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 1134891337
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cc3323337ccd33cb00c0307c3000c0c3000300cd
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 1134891357
noncomputable def c2686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c10334ccd0004c0100c000cc033c01
noncomputable def c2686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330fbc3e30cccf230cbc320cc803e
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2686t⟩
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  decide +kernel
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 1134891377
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfc320cc8cf23337ccd00c300c0304c32
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 1134891397
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cfc3e0cc8cf200cc0cd333700c00c000c0307ccd
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 1134891437
noncomputable def c2689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3040cdc33703c00c0c3000f00c1
noncomputable def c2689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2689tl c2689tr
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2689t⟩
theorem c2689tl_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tl.values = true := by
  decide +kernel
theorem c2689tr_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689tr.values = true := by
  decide +kernel
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2689tl c2689tr (by decide +kernel) c2689tl_closed c2689tr_closed
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 1134891457
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30040c100c003cc0f30c1
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf03ef0f8c3333cbcf2ccc8f32fcc803e
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 1134891477
noncomputable def c2691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcf2f0fbf32ccc8f3233cbc32f334c32c304030c0f00c13334332
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2691t⟩
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  decide +kernel
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 1134891497
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340c100c003cc0f30c1
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cccf2ccc8f32fccbcf2
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 1134891577
noncomputable def c2693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf2f3cbc3e3337ccd00c303c0304332
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2693t⟩
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  decide +kernel
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 1134899217
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323337ccd00cb0c100c0001030700d
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 1134907217
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323337ccd0cc80cd00c00c1c3070cd
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03efcc8cf2f3cb03e
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 2414915217
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cf00ff3cbf3233cbc3ecccbccd0ccb0c100c00c13334f32
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 8814915217
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fc3e0cc8cf2f0cc0cd3337c3000c0c300307ccd
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 15214915217
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c334ccdf3370c100c0c3003040cd
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3300ffcf23ccbf3233cbc3e
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 1134931237
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc13c3340cc10fc3000c10cf04c3f033fc0c0f0000c00f30333c0330c
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcffff3fc0cc33f3fcfccf03e03cf830f23ff3403320f3c8ff3e
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 1134931257
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f3cbc3efcc83323cc8cf233340c1c304f0c00c030cfc33ccd
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 1134931277
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c13337ccd3c33f0c00c030ccc300c1
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3c8c3ef0fb0f23ccbf3203c8cf2
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 1134931297
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320c3c80fcd0ff04f0cd3ff3400c103304330c000c00f300fc3033c1
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcffff30cfcff3f333fccc0f3333ccff3e3c0f80f3efc0ccc3f3
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 1134931337
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c83cf23cf34ffcd00cc800c13c334330c000c00c0c0fc30fccd
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333f0f8f33e3fcfbf333
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
