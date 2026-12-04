import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2575M : Machine 4 := unpackMachine4 14958309217
noncomputable def c2575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf330ffc333cfbf3e33cfc3ef008c3e3334030f0c00f1f33433e
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2575t⟩
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 1) c2575t.values = true := by
  decide +kernel
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 21358245237
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30fb0f1f00bc33f3330cc333300c00c000c03300f1
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 21358245277
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3f30f803ec0f8c33c3c7ccc03c70cc00c00cc3333c02
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 21358245337
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f008cccfc300ccf333c0c0c3000c00c03303030f0c
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3ccc3ff0fff3ef0cfc3ef308c3e3cfbf33
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 21358245377
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf308c3e3c0bc020c0bf020fc7ccc03c40cc00c00f03330c02
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30ffcf300ffc3ffccc033f0cff3e0cf8f3e33f8cf3
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 21358245397
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf308c3ef00bf02330bccc03c40cc00c00f033303f1
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc333fccccfe3cfbf3ef0cfcf3
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 21358245477
noncomputable def c2581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3ef0fbc33f3f00f100c00fc33f3c02
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2581t⟩
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  decide +kernel
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 21358245497
noncomputable def c2582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3ef0ccc3ff3f00f100c00fc33f3c02
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2582t⟩
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  decide +kernel
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 21358245537
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f003f3cfc
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff30ffc3ff3fcffef008c3e33fbc33
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 21358245577
noncomputable def c2584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c00f003f03fc
noncomputable def c2584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3eff08c3ef0f83c2fc08cc2f308fc2
noncomputable def c2584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2584tll c2584tlr
noncomputable def c2584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc333fcccffe33fbcfe0ffbffe
noncomputable def c2584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c2584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2584trl c2584trr
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2584t⟩
theorem c2584tll_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tll.values = true := by
  decide +kernel
theorem c2584tlr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tlr.values = true := by
  decide +kernel
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2584tll c2584tlr (by decide +kernel) c2584tll_closed c2584tlr_closed
theorem c2584trl_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584trl.values = true := by
  decide +kernel
theorem c2584trr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584trr.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2584trl c2584trr (by decide +kernel) c2584trl_closed c2584trr_closed
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 21358245597
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f008ffcfff00f133f3cfc00c03f003f03fc
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fccc3f33f8ffef0cfc3f
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 878613257
noncomputable def c2586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cfccdc3c4ccdf0c8f0cfc3030c00c3c30cc300f1
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2586t⟩
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  decide +kernel
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 878613277
noncomputable def c2587tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c30030cc0c30300c3ccc3f330cc030333030cc3c33000cc00030cc0c3f030c0cc33330
noncomputable def c2587tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd3f3c7fcf10f3c4ccf1f33c73cf1033c400f1c03c4f30c0cc33330cfcc330cf1
noncomputable def c2587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c2587tll c2587tlr
noncomputable def c2587trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cb00f2303cbf032ff334c032003cb3ccdf33343ccdc3334f0cdfc3340ccd33334fccd
noncomputable def c2587trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3fc3ccfcf3fc0cff33e3c0ccf0f3cccfbf03e0ccfbccf2c33c8ccf20c0f8f33e
noncomputable def c2587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2587trl c2587trr
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2587t⟩
theorem c2587tll_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tll.values = true := by
  decide +kernel
theorem c2587tlr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tlr.values = true := by
  decide +kernel
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c2587tll c2587tlr (by decide +kernel) c2587tll_closed c2587tlr_closed
theorem c2587trl_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587trl.values = true := by
  decide +kernel
theorem c2587trr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587trr.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2587trl c2587trr (by decide +kernel) c2587trl_closed c2587trr_closed
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 878613297
noncomputable def c2588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3f0cc0f3f0c8ccdf334c3e03c4f0cfc3030c00c3c30cc330f1
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2588t⟩
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 1) c2588t.values = true := by
  decide +kernel
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 878613337
noncomputable def c2589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030f00cfcfc3fff000033ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc333fccc0fc30ff0cffc30330c3cc30fc0c030303c0cff033f30c
noncomputable def c2589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2589tll c2589tlr
noncomputable def c2589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0cbfc32fcf34ffcdfff34fccdff334f0cdfff3000f1fc334f3cd
noncomputable def c2589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333fccc3c3e3c0ccfc33fcfcbfff2ffccbf0f2ff3c8303e
noncomputable def c2589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2589trl c2589trr
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2589t⟩
theorem c2589tll_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tll.values = true := by
  decide +kernel
theorem c2589tlr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tlr.values = true := by
  decide +kernel
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2589tll c2589tlr (by decide +kernel) c2589tll_closed c2589tlr_closed
theorem c2589trl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trl.values = true := by
  decide +kernel
theorem c2589trr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trr.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2589trl c2589trr (by decide +kernel) c2589trl_closed c2589trr_closed
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 878613357
noncomputable def c2590tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c2590tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00cfffc0000c0c033f3f03f3c3fcf03cfc0fff0
noncomputable def c2590tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c2590tlll c2590tllr
noncomputable def c2590tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3cc33f30c03c30030c0f030fc0cff030330c
noncomputable def c2590tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xd000c40c31003c7f3ccffc33f0ccff333ffcc
noncomputable def c2590tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c2590tlrl c2590tlrr
noncomputable def c2590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2590tll c2590tlr
noncomputable def c2590trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc34f30dfcc34ff0d0f034fc0d3c037f00d03037fc0d
noncomputable def c2590trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd0cf34f3cdfcf34fccd3c337f0cd0f337fccd
noncomputable def c2590trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2590trll c2590trlr
noncomputable def c2590trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff320cccbf3320fcc83c32fff343032fc0cbfc32
noncomputable def c2590trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff333c0ccfc333cccc303eff3cbf3f2fffc83c3e
noncomputable def c2590trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2590trrl c2590trrr
noncomputable def c2590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2590trl c2590trr
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2590t⟩
theorem c2590tlll_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tlll.values = true := by
  decide +kernel
theorem c2590tllr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tllr.values = true := by
  decide +kernel
theorem c2590tll_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c2590tlll c2590tllr (by decide +kernel) c2590tlll_closed c2590tllr_closed
theorem c2590tlrl_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tlrl.values = true := by
  decide +kernel
theorem c2590tlrr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tlrr.values = true := by
  decide +kernel
theorem c2590tlr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c2590tlrl c2590tlrr (by decide +kernel) c2590tlrl_closed c2590tlrr_closed
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2590tll c2590tlr (by decide +kernel) c2590tll_closed c2590tlr_closed
theorem c2590trll_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trll.values = true := by
  decide +kernel
theorem c2590trlr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trlr.values = true := by
  decide +kernel
theorem c2590trl_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2590trll c2590trlr (by decide +kernel) c2590trll_closed c2590trlr_closed
theorem c2590trrl_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trrl.values = true := by
  decide +kernel
theorem c2590trrr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trrr.values = true := by
  decide +kernel
theorem c2590trr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2590trrl c2590trrr (by decide +kernel) c2590trrl_closed c2590trrr_closed
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2590trl c2590trr (by decide +kernel) c2590trl_closed c2590trr_closed
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 878613377
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cbf0f23c337f0cdfc0c8f30cfcc33f00c000c3f0300cc3000f1
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fccccf033fc0cc33330f0f8fc3e3c0fbf03e030fbfc3e
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 878613457
noncomputable def c2592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc33f0c8ccdf334c3e33c7f3c03c433c00c3c303cf3cf1
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  decide +kernel
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 878613477
noncomputable def c2593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3333cbccdf0cbcf203c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  decide +kernel
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 878613497
noncomputable def c2594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0fbc3230fbc333337f3c03c433c00c3c303cf3ccd
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2594t⟩
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 1) c2594t.values = true := by
  decide +kernel
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 878613557
noncomputable def c2595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd0f334f0cd003c40cf1fc334333c3ccf00330000c3f03000cf3f33c
noncomputable def c2595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3fc0ccf0f3fc3cc333efccf8303eff337f032fc0f8f033
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2595t⟩
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  decide +kernel
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 878621217
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x167c98540004ad46150000f930a040005a8c2810000f7c9854058cacf7c801623959f40058bdef7c8000000006016938000180016367bdf200000003281
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cad48b20156000120c002800058e000af7ca2c8002d9f28b2000b67be514002cacf945015601cac940028e56a2d000af7be514ab48000382
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735647381789) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x72b4ad4b3e4f7c80394acfb3def7bc0018000), (unpackWindows 4 3 5 0x15655a40028000), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 2) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735647381789) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 878629217
noncomputable def c2597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc3330fbccdf0c80f100c3c303337c3e
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2597t⟩
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  decide +kernel
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 2158637217
noncomputable def c2598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f103c30f000c3030f0c00f1
noncomputable def c2598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc33f03c30ff0f8cfef337c3230fbcfe
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  decide +kernel
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 3438637217
noncomputable def c2599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f30fbc33cc3cccdf3340f100c3c30c3c7c32
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2599t⟩
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  decide +kernel
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 5998637217
noncomputable def c2600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc3cfc3303cc30ff0c8ccdf3340f100c3c30c3c4c3e
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2600t⟩
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 1) c2600t.values = true := by
  decide +kernel
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 9838637217
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa38524b4002bdef85d0000f830a04000524c2812ad2000e07405bc28f7c0016e3851f2005bbdef7c0000000006016938000180016f47bdf000000003281
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4292617015601c289c05580004830000f7c185c00051f0617000af7c2ec8002d1f0bb2000b0a3e174ab48000382000a0001638002c292bb2
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 757004381) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70a4292a3e0f7c0038428fa3def7bc0018000), (unpackWindows 4 3 5 0x15655a40028000), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 757004381) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 12398637217
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x130a5e194ab48000382001377be194ab4800381d0012f7be194004d2ef86502723852f2009cd2ef7c002730a5df0009cbdef7c0000000006016938000180027377bdf000000003281
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x14bc289c0028e1492f0000f7c289c0004292617015601c289c0005df0a270000f85120c05580004830001493120c004ddf0cd200130a4b2c8004bdf0cd200134bc33480005e14483
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x852e385214952f0bbe0f7c003852efbbdef7bc0018000), (unpackWindows 5 3 5 0xab2ad200240028000), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 16238637217
noncomputable def c2603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ccc3ef0f833ff337cf133340f100c3c3033c7c32
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2603t⟩
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 1) c2603t.values = true := by
  decide +kernel
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 18798637217
noncomputable def c2604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3cfc3333cc33f30fbccdf0c80f100c3c303337c3e
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2604t⟩
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 1) c2604t.values = true := by
  decide +kernel
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 22638637217
noncomputable def c2605tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f778e1592d7ad2000e0740028e1592d2dde38564b4000564d2810000000060169380001800000000ca04ab4800381d
noncomputable def c2605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb778070bd67dde0001638002c2b2bb6000b2acaed9eb480003822ddf5956575f77d65595d2ad20000e08002800058e
noncomputable def c2605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761616733) c2605tll c2605tlr
noncomputable def c2605trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x558070aa7bbd6000120c00042b269700012ac9a5df77cab2bd62ddf0acaf59f77c2b2bd62ddf2acaf580558000483
noncomputable def c2605trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2efbd6557cb016e3855f2eefb8e157cb016f5955f2eefbcab2abf016f0acaafeefbc2b2abf016f2acaafeefb80037c3
noncomputable def c2605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3226997295783) c2605trl c2605trr
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162382277590) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1595470acab2856401c00018000), (unpackWindows 10 3 5 0x2efb80b77dde5bbeef580ab7ad255a40028000), c2605t⟩
theorem c2605tll_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tll.values = true := by
  decide +kernel
theorem c2605tlr_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tlr.values = true := by
  decide +kernel
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761616733) c2605tll c2605tlr (by decide +kernel) c2605tll_closed c2605tlr_closed
theorem c2605trl_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605trl.values = true := by
  decide +kernel
theorem c2605trr_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605trr.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3226997295783) c2605trl c2605trr (by decide +kernel) c2605trl_closed c2605trr_closed
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162382277590) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 23918637217
noncomputable def c2606t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33fff3f83cfe3f3f8f0330c0fbf0cdfc0c800f1000c3f0303c3340cfe
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2606t⟩
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 2) c2606t.values = true := by
  decide +kernel
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 25198637217
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc0ff33c0fcf0330cff83ffe00fcc30fefc0c8303e3c3340030fc0c000f1fc3343cfe
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fffff3fc3cff3f3fcf0fffccfc30ff033fc03ff
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62271) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 2) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62271) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 25198677217
noncomputable def c2608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3230f8cfd00c3c3003c7cfd
noncomputable def c2608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2608tl c2608tr
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608tl_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tl.values = true := by
  decide +kernel
theorem c2608tr_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608tr.values = true := by
  decide +kernel
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2608tl c2608tr (by decide +kernel) c2608tl_closed c2608tr_closed
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 878693237
noncomputable def c2609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3230f8cfd03c70f1f3f4fcc0f333cc0330030f0c000cc333fcc
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2609t⟩
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  decide +kernel
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 878693337
noncomputable def c2610tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c3c033fff0ff3c3f3f000033f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c2610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fccc0cf33ff0c0fc30ff0cfc330f30cfcc30fc0c030303c0cff0300f0c
noncomputable def c2610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c2610tll c2610tlr
noncomputable def c2610trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffdffff4f3fd3f3f7fcfdfcff400f13c3f4ffccfcf303fccfff33f0fd
noncomputable def c2610trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333fcccf0330c0f83c3e3f0cffcf2fcfcbff32ff0cbf332fc3cbfff2
noncomputable def c2610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2610trl c2610trr
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2610t⟩
theorem c2610tll_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tll.values = true := by
  decide +kernel
theorem c2610tlr_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tlr.values = true := by
  decide +kernel
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c2610tll c2610tlr (by decide +kernel) c2610tll_closed c2610tlr_closed
theorem c2610trl_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610trl.values = true := by
  decide +kernel
theorem c2610trr_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610trr.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2610trl c2610trr (by decide +kernel) c2610trl_closed c2610trr_closed
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 2) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 878693357
noncomputable def c2611tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca04000426e281015b6842130056ced084c015a39da1500004ed5714015601cec9000042137140000000060169380001800001684dc50056c21084c
noncomputable def c2611tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ced56ba0156000120c002800058e000b084dae8002da136ba000b68426d4002ced09b52ad2000e6740028e76aad000b08426d4ab48000382
noncomputable def c2611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95085185) c2611tl c2611tr
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x73b4ed5b427084c039ced0b42108400018000), (unpackWindows 4 3 5 0x15655a40028000), c2611t⟩
theorem c2611tl_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tl.values = true := by
  decide +kernel
theorem c2611tr_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611tr.values = true := by
  decide +kernel
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 2) c2611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95085185) c2611tl c2611tr (by decide +kernel) c2611tl_closed c2611tr_closed
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 878693437
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f3f40f133f7c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 878693457
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0cccfdf3f7c323ff3ffc00c3c300ff00f1
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 3438701217
noncomputable def c2614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdffc73f13fc703df3c70f133c703100c3c3003c43f1
noncomputable def c2614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccffffbcfe3ffbc33f0fbc3230fbffdcff4ffd30c8cfe
noncomputable def c2614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2614tl c2614tr
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2614t⟩
theorem c2614tl_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tl.values = true := by
  decide +kernel
theorem c2614tr_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614tr.values = true := by
  decide +kernel
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2614tl c2614tr (by decide +kernel) c2614tl_closed c2614tr_closed
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 4718701217
noncomputable def c2615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c0c30f0c30f1
noncomputable def c2615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c2615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2615tll c2615tlr
noncomputable def c2615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfecffb0fef0cb03e30f8cfe
noncomputable def c2615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f30cfc33303cccf
noncomputable def c2615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2615trl c2615trr
noncomputable def c2615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2615tl c2615tr
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2615t⟩
theorem c2615tll_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tll.values = true := by
  decide +kernel
theorem c2615tlr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tlr.values = true := by
  decide +kernel
theorem c2615tl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2615tll c2615tlr (by decide +kernel) c2615tll_closed c2615tlr_closed
theorem c2615trl_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615trl.values = true := by
  decide +kernel
theorem c2615trr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615trr.values = true := by
  decide +kernel
theorem c2615tr_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2615trl c2615trr (by decide +kernel) c2615trl_closed c2615trr_closed
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2615tl c2615tr (by decide +kernel) c2615tl_closed c2615tr_closed
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 5998701217
noncomputable def c2616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd30cb3fdf3f43fd3ff7ff1cfc4ff1c3c4030f0c00f10fc4cfd
noncomputable def c2616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cfcf3f0cff03c0cff33c00fc0cfc33fff8cfef3f8ffe00cf00f
noncomputable def c2616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2616tl c2616tr
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2616t⟩
theorem c2616tl_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tl.values = true := by
  decide +kernel
theorem c2616tr_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616tr.values = true := by
  decide +kernel
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2616tl c2616tr (by decide +kernel) c2616tl_closed c2616tr_closed
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 9838701217
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa39deab4002c210abd00013bd5a54ab4800399d015601cee940005ead28100010855a54000000328100000000601693800018000010ab4a040005e15695
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57cef0857015e39de15c0558000483015f084215c057de10857000b0855ed8002de157b6000b3bc2af4ab48000382000a0001638002cef57b6
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769723069) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x73bcef5bc2b0854039cef0bc2108400018000), (unpackWindows 4 3 5 0x15655a40028000), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 2) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769723069) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 11118701217
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e3ff7ffdf0c8cfdf3f40f100c3c300fc43fd
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fcf3ffcfc0f3ffbffefcf8cfef3fbc33
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 12398701217
noncomputable def c2619tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x13b976bf4004f65dafd00012ed7694ab48003a9d015601d76940028ebbbad0001daeca0400000032810001bbb4a0409fd772ee0000000006016938000180027f2ecbb800005777695
noncomputable def c2619tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x163d97655c0588ebb95f000b2ecb11c0007658717000b5dcb11c058ee5d95700012c3920c002cbb58ee0156000120c004ee58fba000a0001638002d7778b60013d963ee80006e58717
noncomputable def c2619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735647368066) c2619tl c2619tr
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xecbbb97475df658dcb15dde5da807597655dc80018000), (unpackWindows 5 3 5 0xab2ad200240028000), c2619t⟩
theorem c2619tl_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tl.values = true := by
  decide +kernel
theorem c2619tr_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619tr.values = true := by
  decide +kernel
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 2) c2619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735647368066) c2619tl c2619tr (by decide +kernel) c2619tl_closed c2619tr_closed
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 16238701217
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c3c30f0c43f1
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fccfefff7c3230f8ffe
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
noncomputable def c2621M : Machine 4 := unpackMachine4 17518701217
noncomputable def c2621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c2621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2621tl c2621tr
noncomputable def c2621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2621t⟩
theorem c2621tl_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tl.values = true := by
  decide +kernel
theorem c2621tr_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621tr.values = true := by
  decide +kernel
theorem c2621t_closed : every (GhostNGram.checkLocal c2621M c2621S 1) c2621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2621tl c2621tr (by decide +kernel) c2621tl_closed c2621tr_closed
noncomputable def c2621 : VerifiedNonhalting4 := ⟨c2621M,
  GhostNGram.check_neverHalts c2621M c2621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2621t_closed)⟩
noncomputable def c2622M : Machine 4 := unpackMachine4 18798701217
noncomputable def c2622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff43f100c3c3003c4cfd
noncomputable def c2622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffef0c8c3e33fbc33
noncomputable def c2622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2622tl c2622tr
noncomputable def c2622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2622t⟩
theorem c2622tl_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tl.values = true := by
  decide +kernel
theorem c2622tr_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622tr.values = true := by
  decide +kernel
theorem c2622t_closed : every (GhostNGram.checkLocal c2622M c2622S 1) c2622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2622tl c2622tr (by decide +kernel) c2622tl_closed c2622tr_closed
noncomputable def c2622 : VerifiedNonhalting4 := ⟨c2622M,
  GhostNGram.check_neverHalts c2622M c2622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2622t_closed)⟩
noncomputable def c2623M : Machine 4 := unpackMachine4 22638701217
noncomputable def c2623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff43f100c3c3003c4cfd
noncomputable def c2623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffef0c8c3e33fbc33
noncomputable def c2623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2623tl c2623tr
noncomputable def c2623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2623t⟩
theorem c2623tl_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tl.values = true := by
  decide +kernel
theorem c2623tr_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623tr.values = true := by
  decide +kernel
theorem c2623t_closed : every (GhostNGram.checkLocal c2623M c2623S 1) c2623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2623tl c2623tr (by decide +kernel) c2623tl_closed c2623tr_closed
noncomputable def c2623 : VerifiedNonhalting4 := ⟨c2623M,
  GhostNGram.check_neverHalts c2623M c2623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2623t_closed)⟩
noncomputable def c2624M : Machine 4 := unpackMachine4 23918701217
noncomputable def c2624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffdf3f43fd3ff43f100c3c3003c4cfd
noncomputable def c2624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffe30f8cfef3fbffe
noncomputable def c2624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2624tl c2624tr
noncomputable def c2624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2624t⟩
theorem c2624tl_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tl.values = true := by
  decide +kernel
theorem c2624tr_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624tr.values = true := by
  decide +kernel
theorem c2624t_closed : every (GhostNGram.checkLocal c2624M c2624S 1) c2624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2624tl c2624tr (by decide +kernel) c2624tl_closed c2624tr_closed
noncomputable def c2624 : VerifiedNonhalting4 := ⟨c2624M,
  GhostNGram.check_neverHalts c2624M c2624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2624t_closed)⟩
noncomputable def c2625M : Machine 4 := unpackMachine4 25198701217
noncomputable def c2625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f8ffef0cccff
noncomputable def c2625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2625tl c2625tr
noncomputable def c2625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2625t⟩
theorem c2625tl_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tl.values = true := by
  decide +kernel
theorem c2625tr_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625tr.values = true := by
  decide +kernel
theorem c2625t_closed : every (GhostNGram.checkLocal c2625M c2625S 1) c2625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2625tl c2625tr (by decide +kernel) c2625tl_closed c2625tr_closed
noncomputable def c2625 : VerifiedNonhalting4 := ⟨c2625M,
  GhostNGram.check_neverHalts c2625M c2625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2625t_closed)⟩
noncomputable def c2626M : Machine 4 := unpackMachine4 4718709217
noncomputable def c2626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbcfdf0cb0f100c3c3003c4cfd
noncomputable def c2626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fffe0ffb3fe3ff8c33
noncomputable def c2626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2626tl c2626tr
noncomputable def c2626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2626t⟩
theorem c2626tl_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tl.values = true := by
  decide +kernel
theorem c2626tr_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626tr.values = true := by
  decide +kernel
theorem c2626t_closed : every (GhostNGram.checkLocal c2626M c2626S 1) c2626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2626tl c2626tr (by decide +kernel) c2626tl_closed c2626tr_closed
noncomputable def c2626 : VerifiedNonhalting4 := ⟨c2626M,
  GhostNGram.check_neverHalts c2626M c2626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2626t_closed)⟩
noncomputable def c2627M : Machine 4 := unpackMachine4 5998709217
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f4c32f0cb0f100c3c3003c4cfd
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c033cff8ffefffbc33
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 1) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 11118709217
noncomputable def c2628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ef0c8c3ef0f8cfd00c3c3003c7cfd
noncomputable def c2628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333fffefcf83fe3ffbc33
noncomputable def c2628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2628tl c2628tr
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2628t⟩
theorem c2628tl_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tl.values = true := by
  decide +kernel
theorem c2628tr_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628tr.values = true := by
  decide +kernel
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2628tl c2628tr (by decide +kernel) c2628tl_closed c2628tr_closed
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 12398709217
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4af1aa6000a00016380558071aa600137bde394004ba578e500132bde394ab480003820000000ca0409cdef7bb80272374af2009cba57bb800000000601693800018002732bdeee0ab4800389d
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5eee957015601ba55c0004aee957002b2bddd1caba8003747002ae95dd1c00adef77470000e94985c0004a4c4830001774920c004deeecca0012e94b2c8004caeecca0156000120c0028dd292f
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99556006) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f7bcaf774aee9486e95eee95dc01b80018000), (unpackWindows 5 3 5 0xab2ad200240028000), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 2) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 2) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 2) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99556006) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 16238709217
noncomputable def c2630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c2630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2630tl c2630tr
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2630t⟩
theorem c2630tl_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tl.values = true := by
  decide +kernel
theorem c2630tr_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630tr.values = true := by
  decide +kernel
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2630tl c2630tr (by decide +kernel) c2630tl_closed c2630tr_closed
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 17518709217
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc3330fbcfdf0c80f100c3c3033f7c3e
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 18798709217
noncomputable def c2632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccffefffbc3f30fbcfdf0c80f100c3c3033f43fe
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2632t⟩
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  decide +kernel
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 23918709217
noncomputable def c2633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cfcfdf0c80f100c3c3033f4c3e
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2633t⟩
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  decide +kernel
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 25198709217
noncomputable def c2634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fef0c8c3e33f8cfd00c3c3003c7cfd
noncomputable def c2634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c2634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2634tl c2634tr
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2634t⟩
theorem c2634tl_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tl.values = true := by
  decide +kernel
theorem c2634tr_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634tr.values = true := by
  decide +kernel
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2634tl c2634tr (by decide +kernel) c2634tl_closed c2634tr_closed
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 3438717217
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8c3e33f7cfd30cb0f103f703100c3c3003c70fd
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f0f3f3cfcfccff3f3fbc330fcfff3
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 4718717217
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e03fb03233f7cfdf0cb0f103f7c3000c0c3003c70fd
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf303fc0fcf3f3f33fcfc3333fbcfe0fcfff3
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 5998717217
noncomputable def c2637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f4c32f0cb0f100c3c3003c4cfd
noncomputable def c2637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cff0cc00f033c3cf
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2637t⟩
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tl.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637tr.values = true := by
  decide +kernel
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 1) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 11118717217
noncomputable def c2638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3e0cf8f3e30fbc320ccbc3ef3f40f133f4cf000c3c303fc03fd
noncomputable def c2638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fff3f03c3cf0fcccf3f3cfffef3f8ffef0ccff3
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2638t⟩
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tl.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638tr.values = true := by
  decide +kernel
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 1) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 16238717217
noncomputable def c2639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ef0cc3ff33f7cfd00c3c3003c7c32
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2639t⟩
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 1) c2639t.values = true := by
  decide +kernel
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 17518717217
noncomputable def c2640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfef0cc3ff30fbcfdf0c80f100c3c3033f4cfe
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2640t⟩
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 1) c2640t.values = true := by
  decide +kernel
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 18798717217
noncomputable def c2641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2641t⟩
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 1) c2641t.values = true := by
  decide +kernel
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 22638717217
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f333f8ffef0cfc3f
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 1) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 23918717217
noncomputable def c2643t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ff0cffcf3ffffff83ffe3fff8f0330c0fbf0fdfc0c800f1000c3f0303c3f40ffe
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2643t⟩
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643t.values = true := by
  decide +kernel
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 25198717217
noncomputable def c2644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3230f8cfd00c3c3003c7cfd
noncomputable def c2644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2644t⟩
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tl.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644tr.values = true := by
  decide +kernel
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 1) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 879413257
noncomputable def c2645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f30fcc033000c0c30f0c3330
noncomputable def c2645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc3c33f0c3330fcc
noncomputable def c2645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2645tll c2645tlr
noncomputable def c2645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340cdf3c700dcc370cd
noncomputable def c2645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fcccf3ef3c8c3ef0fbf3e
noncomputable def c2645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2645trl c2645trr
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2645t⟩
theorem c2645tll_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tll.values = true := by
  decide +kernel
theorem c2645tlr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tlr.values = true := by
  decide +kernel
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2645tll c2645tlr (by decide +kernel) c2645tll_closed c2645tlr_closed
theorem c2645trl_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trl.values = true := by
  decide +kernel
theorem c2645trr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645trr.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2645trl c2645trr (by decide +kernel) c2645trl_closed c2645trr_closed
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 1) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 11119365297
noncomputable def c2646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80f10fc4ccc00c00f00333ccc
noncomputable def c2646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00fc03ccfef0c8c3ef0fbc33
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2646t⟩
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tl.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646tr.values = true := by
  decide +kernel
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 1) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 23919365297
noncomputable def c2647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc8ff233c83f1f0cbcf2ff303cc3f30ccc00c03f0f3300f1
noncomputable def c2647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfffffff3fc0ffc3fc3ffc0ffffef0cfcfe30f8cfe3ffbc3f
noncomputable def c2647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2647tl c2647tr
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2647t⟩
theorem c2647tl_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tl.values = true := by
  decide +kernel
theorem c2647tr_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647tr.values = true := by
  decide +kernel
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2647tl c2647tr (by decide +kernel) c2647tl_closed c2647tr_closed
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 879365337
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032ff0c8f3cc3ff3000f10fc30f0cc000c00c0c0cc30fccc
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333fccc3c3e3c0ccfc33fcfcbfff2ffccbf0f2ff3c8303e
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 2) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 879381357
noncomputable def c2649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc333c37f0df0cb0f10c37ccc00c0ccc03c730d
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2649t⟩
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 1) c2649t.values = true := by
  decide +kernel
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 879397357
noncomputable def c2650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fbf0df0cbc33cc370f10c37ccc00c0ccc03c4f0d
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2650t⟩
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  decide +kernel
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 879413357
noncomputable def c2651tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3003cc3cf30f0cc000c00c0c00330fccc
noncomputable def c2651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c83f0d0c0c800f1000c4033103cc4330d
noncomputable def c2651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c2651tll c2651tlr
noncomputable def c2651trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc83cf2ff3c830f2ff0cbf332ffccbf0f2
noncomputable def c2651trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcccfc333cccc3c3e0ffcbfff20c0f8f033
noncomputable def c2651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2651trl c2651trr
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2651t⟩
theorem c2651tll_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tll.values = true := by
  decide +kernel
theorem c2651tlr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tlr.values = true := by
  decide +kernel
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c2651tll c2651tlr (by decide +kernel) c2651tll_closed c2651tlr_closed
theorem c2651trl_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651trl.values = true := by
  decide +kernel
theorem c2651trr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651trr.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2651trl c2651trr (by decide +kernel) c2651trl_closed c2651trr_closed
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 879461357
noncomputable def c2652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfc323cf7f3d30f8cf1f3c7ccc00c0ccc03c433d
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2652t⟩
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  decide +kernel
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 879477357
noncomputable def c2653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc3ef0c8c3ef0cc33d3cf7ccc00c0ccc03c7f3d
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  decide +kernel
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 879493357
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0cc3ff20c0f83cf2fc0c830f20cfc800f100cc40f3100f3000303c3300ccc03f30333d
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 879365377
noncomputable def c2655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff3e0cf8f3ef0cfc3230fbccc00c0ccc03c7c3e
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2655t⟩
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  decide +kernel
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 3439365397
noncomputable def c2656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0cc30fcc3f0f1f0cbccc00c0ccc03c4c3e
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2656t⟩
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  decide +kernel
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 8559365397
noncomputable def c2657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300cc3333cccf030f0c00c000c3033f0c
noncomputable def c2657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc32ff300f130c8f32
noncomputable def c2657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2657tll c2657tlr
noncomputable def c2657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc033f0cc333fcfbcfe30fbc3e3cfbffe
noncomputable def c2657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0fffcc00f303c30f
noncomputable def c2657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2657trl c2657trr
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2657t⟩
theorem c2657tll_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tll.values = true := by
  decide +kernel
theorem c2657tlr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tlr.values = true := by
  decide +kernel
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2657tll c2657tlr (by decide +kernel) c2657tll_closed c2657tlr_closed
theorem c2657trl_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657trl.values = true := by
  decide +kernel
theorem c2657trr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657trr.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2657trl c2657trr (by decide +kernel) c2657trl_closed c2657trr_closed
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 11119365397
noncomputable def c2658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7fcc03c7ccc00c00f03330fcc
noncomputable def c2658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbff2f0cbf32f3c803e
noncomputable def c2658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2658tll c2658tlr
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30fffcfc0f3c3ff33f0ccf33fff8cfef3f8ffe30cfcf3
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2658t⟩
theorem c2658tll_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tll.values = true := by
  decide +kernel
theorem c2658tlr_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tlr.values = true := by
  decide +kernel
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2658tll c2658tlr (by decide +kernel) c2658tll_closed c2658tlr_closed
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 16239365397
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3330fbc3e0cfccf1f3c7ccc00c0ccc03c7c32
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 21359365397
noncomputable def c2660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c2660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffc8cf20fc7c32fccbcf2
noncomputable def c2660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2660tll c2660tlr
noncomputable def c2660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfffef0cfcfe3cfbf3e33f8ffe
noncomputable def c2660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33ff3cfff3f0fcf3f
noncomputable def c2660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2660trl c2660trr
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2660t⟩
theorem c2660tll_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tll.values = true := by
  decide +kernel
theorem c2660tlr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tlr.values = true := by
  decide +kernel
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2660tll c2660tlr (by decide +kernel) c2660tll_closed c2660tlr_closed
theorem c2660trl_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660trl.values = true := by
  decide +kernel
theorem c2660trr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660trr.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2660trl c2660trr (by decide +kernel) c2660trl_closed c2660trr_closed
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 23919365397
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbcf2fcc80f2ffc83f1ff300f1f3300300fc0ccc3f33c32
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffcf3f0cff333ff80fe33fbcfefffbff3
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 879429437
noncomputable def c2662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334cfc00c3c30f0f3cfc
noncomputable def c2662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c2662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2662tl c2662tr
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2662t⟩
theorem c2662tl_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tl.values = true := by
  decide +kernel
theorem c2662tr_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662tr.values = true := by
  decide +kernel
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2662tl c2662tr (by decide +kernel) c2662tl_closed c2662tr_closed
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 879493437
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f3f40f133f7c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 5999365537
noncomputable def c2664tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32b600f5bc06320001ea9000280f59ac2ad803d6f000558007aa400000000600000566f18000007acde516c80007aa4
noncomputable def c2664tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16c61eb7cb166567adf2c4ab61eb7cb1cad87adf2c40559eb7cb1631803d6f0000000032810001378ca057959eb7cb1
noncomputable def c2664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1564979715008) c2664tll c2664tlr
noncomputable def c2664trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x558000483caf203d57796cc80f55de633203d5778002d66f58e2ad20000e099048000382000a0001638abc80f55de
noncomputable def c2664trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5b18001d95d79580076576656001d95c0559eb363f6320000120f2b6000081f6318000207cab600f564f
noncomputable def c2664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1565515580547) c2664trl c2664trr
noncomputable def c2664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702449872049) c2664tl c2664tr
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf53d6759bc0038000), (unpackWindows 15 3 5 0xc6656cce5792af2c6416c8318c5b1995b0ab6332b5e5602ac0028000), c2664t⟩
theorem c2664tll_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tll.values = true := by
  decide +kernel
theorem c2664tlr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tlr.values = true := by
  decide +kernel
theorem c2664tl_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1564979715008) c2664tll c2664tlr (by decide +kernel) c2664tll_closed c2664tlr_closed
theorem c2664trl_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664trl.values = true := by
  decide +kernel
theorem c2664trr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664trr.values = true := by
  decide +kernel
theorem c2664tr_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1565515580547) c2664trl c2664trr (by decide +kernel) c2664trl_closed c2664trr_closed
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 2) c2664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702449872049) c2664tl c2664tr (by decide +kernel) c2664tl_closed c2664tr_closed
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 8559365537
noncomputable def c2665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f3c3c00c03f030f0f3c
noncomputable def c2665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc32fcc80f10ff0ffcfff03f1
noncomputable def c2665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2665tll c2665tlr
noncomputable def c2665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fff3fccfcf3f03fffef3f8ffefcf8c3ef0f8f3e33fbc33
noncomputable def c2665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2665tl c2665tr
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2665t⟩
theorem c2665tll_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tll.values = true := by
  decide +kernel
theorem c2665tlr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tlr.values = true := by
  decide +kernel
theorem c2665tl_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2665tll c2665tlr (by decide +kernel) c2665tll_closed c2665tlr_closed
theorem c2665tr_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665tr.values = true := by
  decide +kernel
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2665tl c2665tr (by decide +kernel) c2665tl_closed c2665tr_closed
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 11119365537
noncomputable def c2666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03c43f1f0c83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c2666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fcf3ffcfc0f3ffbffefcf8cfef3fbc33
noncomputable def c2666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2666tl c2666tr
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666tl_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tl.values = true := by
  decide +kernel
theorem c2666tr_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666tr.values = true := by
  decide +kernel
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2666tl c2666tr (by decide +kernel) c2666tl_closed c2666tr_closed
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 12399365537
noncomputable def c2667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f003f3cfc
noncomputable def c2667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf3230cbc323ccbcf2
noncomputable def c2667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2667tll c2667tlr
noncomputable def c2667trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc033f0ccffefcf8cfef3fbffe
noncomputable def c2667trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0fffcc00f303cf0f
noncomputable def c2667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2667trl c2667trr
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2667t⟩
theorem c2667tll_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tll.values = true := by
  decide +kernel
theorem c2667tlr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tlr.values = true := by
  decide +kernel
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2667tll c2667tlr (by decide +kernel) c2667tll_closed c2667tlr_closed
theorem c2667trl_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667trl.values = true := by
  decide +kernel
theorem c2667trr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667trr.values = true := by
  decide +kernel
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2667trl c2667trr (by decide +kernel) c2667trl_closed c2667trr_closed
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 14959365537
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff0f3fcfcff00ffc3c3f3f0fc000c00ff0fc0f033fc
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0333c3fcf3ff0c0f833fe003c40ff1fc0c83ffe
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 2) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 17519365537
noncomputable def c2669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2669t⟩
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tl.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 18799365537
noncomputable def c2670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c03f033f03fc
noncomputable def c2670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffef0c8c3e33fbc33
noncomputable def c2670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2670tl c2670tr
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2670t⟩
theorem c2670tl_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tl.values = true := by
  decide +kernel
theorem c2670tr_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670tr.values = true := by
  decide +kernel
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2670tl c2670tr (by decide +kernel) c2670tl_closed c2670tr_closed
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 21359365537
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c03f033f03fc
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffef0c8c3e33fbc33
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 23919365537
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffe30f8cfef3fbffe
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 25199365537
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f8ffef0cccff
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 879453557
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfffdf0c8c3e03c43fd00c0cfcf3f0ffd
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 879461557
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 2159365577
noncomputable def c2676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbcf10fc40f13ff3ffc33c43fc33f3cfcc0f0030c0c03f0c3f33fc
noncomputable def c2676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ffffbc33333c3fef0f8cfeffcbcf20fc8ff230f8ffe
noncomputable def c2676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2676tl c2676tr
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2676t⟩
theorem c2676tl_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tl.values = true := by
  decide +kernel
theorem c2676tr_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676tr.values = true := by
  decide +kernel
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2676tl c2676tr (by decide +kernel) c2676tl_closed c2676tr_closed
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 4719365577
noncomputable def c2677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fffecff8ffe30ccc3ef0cb03e03c403033f3cfcc3c43fe
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2677t⟩
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  decide +kernel
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 8559365577
noncomputable def c2678tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0f3cfcf0cfc30f3c3c00c03f000f033c
noncomputable def c2678tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03cbcf2ffcbc32fff00f10fc7f32
noncomputable def c2678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2678tll c2678tlr
noncomputable def c2678trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccffefffbc3333fbcfe3cfbf3e03f83fe
noncomputable def c2678trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffccc0ff03ff0f
noncomputable def c2678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2678trl c2678trr
noncomputable def c2678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2678tl c2678tr
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2678t⟩
theorem c2678tll_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tll.values = true := by
  decide +kernel
theorem c2678tlr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tlr.values = true := by
  decide +kernel
theorem c2678tl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2678tll c2678tlr (by decide +kernel) c2678tll_closed c2678tlr_closed
theorem c2678trl_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trl.values = true := by
  decide +kernel
theorem c2678trr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678trr.values = true := by
  decide +kernel
theorem c2678tr_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2678trl c2678trr (by decide +kernel) c2678trl_closed c2678trr_closed
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2678tl c2678tr (by decide +kernel) c2678tl_closed c2678tr_closed
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 11119365577
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf80f100c0cfcf3f3c32
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc330ff8ffefff8cf3
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 12399365577
noncomputable def c2680tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc03c43f133f3cfc00c03f003f0ffc
noncomputable def c2680tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83f23ccbf32f3cbff2
noncomputable def c2680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2680tll c2680tlr
noncomputable def c2680trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cfffef3f83fe3ff8033
noncomputable def c2680trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c2680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2680trl c2680trr
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2680t⟩
theorem c2680tll_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tll.values = true := by
  decide +kernel
theorem c2680tlr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tlr.values = true := by
  decide +kernel
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2680tll c2680tlr (by decide +kernel) c2680tll_closed c2680tlr_closed
theorem c2680trl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680trl.values = true := by
  decide +kernel
theorem c2680trr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680trr.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2680trl c2680trr (by decide +kernel) c2680trl_closed c2680trr_closed
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 17519365577
noncomputable def c2681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cfc3230fbcfc00c0cfc03c7c3e
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2681t⟩
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  decide +kernel
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 18799365577
noncomputable def c2682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc333ffbffef0ffc3230fbcfc00c0cfc03c43fe
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2682t⟩
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  decide +kernel
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 21359365577
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3333f83fe3ffbc3f
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 23919365577
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffef0cfc3230fbcfc00c0cfc03c43fe
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 25199365577
noncomputable def c2685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe30f8cfe0ff80f100c0cfcf3f3c32
noncomputable def c2685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2685t⟩
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tl.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685tr.values = true := by
  decide +kernel
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
