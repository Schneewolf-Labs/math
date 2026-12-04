import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part154
noncomputable def c742M : Machine 4 := unpackMachine4 2603188777
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1300c7c031003c430fc000c330300c0f330fc
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c2fc00833c2ccf0bc0fdc0fc4c3f1303f4f002
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fe00ffb03fe30ff830fe3c0f800fec03fb30fe
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3fcf0f0fc3f0f0fcc03cf00f03c3ccf0f
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 4267044777
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bc02cc0bf023cf00f100c003c30f3002
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0c0cf03303c0fef308c3e3cf8c03
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 4907044777
noncomputable def c744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfc3ff0f3c00c00f030f00fc
noncomputable def c744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f3083c2cf0bf02c00bc02cc0b0c2
noncomputable def c744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c744tll c744tlr
noncomputable def c744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff80fef0f8f3efcf8cfe
noncomputable def c744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fc0f3c3ff33f0cc3333cccc0f
noncomputable def c744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c744trl c744trr
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c744t⟩
theorem c744tll_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tll.values = true := by
  decide +kernel
theorem c744tlr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tlr.values = true := by
  decide +kernel
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c744tll c744tlr (by decide +kernel) c744tll_closed c744tlr_closed
theorem c744trl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trl.values = true := by
  decide +kernel
theorem c744trr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744trr.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c744trl c744trr (by decide +kernel) c744trl_closed c744trr_closed
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 7787044777
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0233f00f10fc4c3c00c00f000f3c3c
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ff8303303ccfe30fbc3e03fbcfe
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 7851044777
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e03f830303c7c0200c003c30f00c2
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 7915044777
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e03f830303c7c0200c003c30f00c2
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 7979044777
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03f8303030fc020308c3c00c003c03c4c3e
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 8107044777
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0c0cc0f3cfbcc230f80fefc080f1f008c3c00c003c3cf00c2
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 8235044777
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc08002f008f3c00c003c30f00f1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c303303c0fef308c3e3cf8003
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 8299044777
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c303303c0fe30f8f3e000c0c2f00bf023cf003000f0c3c03c7cc2
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 8491044777
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c333303ccfef0f80fef3f80c233c7c02f0f003000f0c3c03c4c3e
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 8555044777
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30bc02fc08f3c00c003c30f00f1
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cc0f0c3c0fef308c3e3cf8333
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 8619044777
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f833333cfc020308c3c00c003c03c4c3e
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 8747044777
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2f30bc0203c43f1fc0bc3c3cf003c00c00f030f0cfc
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f0cccc0ff03ccfef3fbf3ef0f8f3e03f83fe
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 8811044777
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0cccc0f3cfbcc230f80fefc080f1f008c3c00c003c3cf00c2
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 8875044777
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0cccc0f3cfbcc230f80fefc080f1f008c3c00c003c3cf00c2
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 8939044777
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2f00bf020308f3c00c003c30f00f1
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3f3303c33330f8f3e03f80f3
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 9003052777
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e03f800d00c0c3c03c7c02
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 9003092777
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e03f800d00c0c3c03c7c02
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 10667044777
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f30f80fe000cc02f0080f100c0c3c000803e
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 11307044777
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c020fc40023008cfc00c00f030f00f1
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303ccfe30fbc3e03f83fe
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 11371044777
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f30f80fe00ccc02f0080f100c0c3c000803e
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 11947044777
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8003003fc0200c0c3c03c4c3e
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 12587044777
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c3fe03f8cfe00ccc3e0fc7c0233f003003c0c3c03c7c3e
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 12651044777
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f8033003fc0200c0c3c03c4c3e
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 14123188777
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbcfdf0080f100c3c3030f0cfd
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffe30fc3fe03f8cfef3f8ffe
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 14123196777
noncomputable def c768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8cfdf3f7c0233f3cfc00c3c3030f00f1
noncomputable def c768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f0ffcfff3ffbffe33fbcfe0ff8c3f
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c768t⟩
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tl.values = true := by
  decide +kernel
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 1) c768tr.values = true := by
  decide +kernel
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 15403052777
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c0233c7cf13337c3cf0c703c00c3c3030f00f1
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f03f8cfef308c3ef0fbcfe
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 15403092777
noncomputable def c770tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0313ccf3f33c3c0c7f03c000c3f0300c0f0333c
noncomputable def c770tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30bf0023c30bf0cd3c3c7f0f13c334f002
noncomputable def c770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c770tll c770tlr
noncomputable def c770trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f8f0fefc3fbf33efc0f8333e3ccf800fe
noncomputable def c770trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfc333f3ccfcf03f3f3fbfcfe0c0fff03f
noncomputable def c770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c770trl c770trr
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c770t⟩
theorem c770tll_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tll.values = true := by
  decide +kernel
theorem c770tlr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tlr.values = true := by
  decide +kernel
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c770tll c770tlr (by decide +kernel) c770tll_closed c770tlr_closed
theorem c770trl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trl.values = true := by
  decide +kernel
theorem c770trr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770trr.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c770trl c770trr (by decide +kernel) c770trl_closed c770trr_closed
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 15403108777
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bccdf3c4ccdf00bc3103c4c3c00c3c30f0f0cf1
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc0fe33f8f3ef0f833efcfbcfe
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 15403116777
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334cf1f3c4ccdf0f3c3100c3c3030f00f1
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33fbcfe30fbc3e03f8c3f
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 15403172777
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc008303efc3f400f13c3f4f0023c0c4f3fcfcff0303c000c3f0300cff3f031
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0fffffe0fff8fffe0c0fcf3fefcffbf0fe003f8f0fe0cff80ffe
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 15403188777
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf00bc3100c3c3030f00f1
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffe30fc3fe03f8cfef3f8ffe
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 15403196777
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fcc3e03fbc3ff3f40f133f4c3c00c3c30f0c7c02
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 18347044777
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00fc0200c0c3c03c4c3e
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 18987044777
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc0230fbcfc00c0c3c33f00f1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fcffe33fbcfe0ffbffe
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 20587044777
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f00bcfc3ff00f130f00fc00c00f00fc0cfc
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefff830333fbcfe30fbc3e03f83fe
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 20651044777
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080f10fc7c0233f3cfc00c0c3c03f0ffc
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffffe0c0cc3ff3f83fef0f80fe33f8ffe
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 20715044777
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30330fc3c230f80fe03c7c0200c0c3c03f00c2
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 20779044777
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3ef0080f10fc43c2f3f00fc33f03f000c00f030f0ffc
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcc3f0f0c03ff0ffffe0c0c3fe33fbcfe3ff80c3
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 20907044777
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330fcf3eff08c3e03fbcc2f00bf0203f003030f0f3c03c43c2
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 21035044777
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2000bc02fc080fc00c0c3c3cf00f1
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fc0feff08c3e3cf8003
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 21099044777
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30bc02fc080fc00c0c3c3cf00f1
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fc0feff08c3e3cf8003
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 21291044777
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1f00bffc03c4cf103f0cfc00c0c3cf0f3cfc
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefff833333fbcfe30fbc3e03f83fe
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 21355044777
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0bcc20f0bf020fc7c023308ffc33f3cfc3cf003003c0c3c03f00f1
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ffff8333f0fc3fe33fbcfefcf8c3ef0f8f3e03f8ffe
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 21419044777
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03c7c020f0bcfc3ff00fc00c0c3c33f3ffc
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fccc3ff0ffffe0ccc3fe33fbcfe3ff8cf3
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 21547044777
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc2f3083c2f0080f10fc7f02f3f00fc33f0c3c00c00f03cf0ffc
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30ffffe0ccfc3f0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 1) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 21611044777
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fcf3eff08c3e03fbcc2f00bf0203f003030f0f3c03c43c2
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 21675044777
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30bc02fc080fc00c0c3c3cf00f1
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fcf3e0f0bfc230f80fe
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 21739044777
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f00bf02f3080fc00c0c3c3cf00f1
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3f330fc33330f8f3e03f80f3
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 21803092777
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cfbcc230f80fef0080f10334c3c00c03303cf3f02
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 21803172777
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04006c3359ac002f0cd66b00029b3548c000000006000001b35180000a0001230002c33548c
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a000169800066a96965bf600020680d5800030200000366ad40d58219abd05d60866af40000009696
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107623041) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3560865f580d580d97d605d60365f5800b9b355ce001b0cd569800066b3bb65bf6000210800bc3355ce
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbade00433bc0068006caf6ade00433bdab78010de600019acef79ab78006de6bade001b79aeb78010de6
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100262844374) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1773360550) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x86406cc335366a00400030000), (unpackWindows 7 3 5 0x5eeb7b56f001a0bac0d58000), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107623041) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100262844374) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1773360550) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 23083044777
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f80fe03c403030f3c02
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 24747044777
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0fe30f8f3e0f0fcc2f00bf023cf00300cc0c3c03c7fc2
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 25387044777
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfef008c3ef0f8ffc03c4c3c00c03f033f03f1
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffe0ff8ffe0fcc0ff
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 25451044777
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfe30fbc3e03f80f10fc4cfc00c0c3c3ff3c02
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f3ffbffe0fcc0ff
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 1323436777
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4ccd03c43f13fc4c3c33f00f000c3c30c3c3cfc
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3ccfef3fbc3ef0c8c3e03f83fe
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 2603436777
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc3f8c3e03f830ff3370f13334c3c00c3c3003c7c32
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 3883436777
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf3340f100c3c3030f30f1
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0fec3c8c3e03f830f
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 7723436777
noncomputable def c801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f3cf000c3c30fcc3ff0
noncomputable def c801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340f1fcf3cfcfff0ccd
noncomputable def c801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c801tll c801tlr
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cffe33fbcfefffbf3ef0f8f3effcbf3203cbcf230f80fe
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tll_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tll.values = true := by
  decide +kernel
theorem c801tlr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tlr.values = true := by
  decide +kernel
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c801tll c801tlr (by decide +kernel) c801tll_closed c801tlr_closed
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 15403436777
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf13337c3c00c3c3030f00f1
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfe30fbc3e03fbcfe
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 16683436777
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdf0cbc3c00c3c3030f00f1
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfe30fbc3e03fbcfe
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 20523436777
noncomputable def c804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c43f13334ffc03f0cfcf3f3ffc
noncomputable def c804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c804tll c804tlr
noncomputable def c804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf2ff37c32fcc83f2
noncomputable def c804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fe03f8cfef3f8ffe
noncomputable def c804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c804trl c804trr
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804tll_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tll.values = true := by
  decide +kernel
theorem c804tlr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tlr.values = true := by
  decide +kernel
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c804tll c804tlr (by decide +kernel) c804tll_closed c804tlr_closed
theorem c804trl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trl.values = true := by
  decide +kernel
theorem c804trr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804trr.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c804trl c804trr (by decide +kernel) c804trl_closed c804trr_closed
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 23083436777
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340f1f3f3ffc3334f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe33fbcfefffbf3ef0f8f3effcbf3203cbcf230f80fe
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 1323516777
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f203c4cfdf3f70fc33f0c3c00c3c3003f3cfc
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3ffbffe0f3ccfef3fbc3effc8c3e03f83fe
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 3883516777
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc3f8c3e03f83cff3f70f133f4c3c00c3c3003c7c32
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 7723516777
noncomputable def c808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7ffc3cf3f3cf3f00f1
noncomputable def c808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c808tll c808tlr
noncomputable def c808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0cbf3203cbff2
noncomputable def c808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffe03f8cfef3fbffe
noncomputable def c808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c808trl c808trr
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tll_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tll.values = true := by
  decide +kernel
theorem c808tlr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tlr.values = true := by
  decide +kernel
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c808tll c808tlr (by decide +kernel) c808tll_closed c808tlr_closed
theorem c808trl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trl.values = true := by
  decide +kernel
theorem c808trr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808trr.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c808trl c808trr (by decide +kernel) c808trl_closed c808trr_closed
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 10283516777
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc8303e0cfc8f032fc0c8f3f23c3f7f0fc003c4303c000c3f0303c3f3f0fd
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3ff3fe0cff8f3fe0cf3c00fe3c3f8ff3e03cf83f3effcfbf0fe
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 14123516777
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfdf3f7c3233f3cfc00c3c3030f00f1
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe03f8cfef3f8ffe
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 15403516777
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30f80fe0ffccfdf3f4c3c00c3c3003c7c32
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 16683516777
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbc3e03fbcfef0c8cfdf3f4c3c00c3c3003c4c3e
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 20523516777
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00f10fc4cfc0ff03f000c3c3030f0ffc
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0ffccfef3fbc3e0fc8c3e03f83fe
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 23083516777
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f7c3233f0ffc00c3c3030f00f1
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fef0f80fe33f8ffe
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 20523556777
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ccdf3340f13ff3c310fc4c3c3fc3ff0f3c0030f0c0cf00fc0cfc
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcffefff80fff3f80fe33f8c3eff37c32f0f83fe
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 1) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 1323596777
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff133343f1f0c40f13fc4c3c33f00f000c3c30c3c3cfc
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3ccfef3fbc3ef0c8c3e03f83fe
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 2603596777
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f0fe30f80fe0c3fccdc3c4ccdf0c4030f0c0c3c03c7c32
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 3883596777
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00cb0f13034ccd30c7c3100c3c3030f00f1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f00f0c3f30f03fb0fe03cb0f230f800f
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 7723596777
noncomputable def c819tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cf3f0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c819tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c0d3c37f0df3c7ff1f0c7f3103c4c0d
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c819tll c819tlr
noncomputable def c819trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbff230fbc3efcc80f23f37fcdf0cbcf2
noncomputable def c819trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffff800f33fbcfe3ff8c0f
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tll.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tlr.values = true := by
  decide +kernel
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trl.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trr.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 10283596777
noncomputable def c820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3f37c0dfc34ccd03c7cf1f0c4f31fcc7ff1
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c820tll c820tlr
noncomputable def c820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cfbff200f8c3e3ccbf3200c8c32f0cbcf2
noncomputable def c820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3ffbffe03f8cfef3f8c0f
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tll.values = true := by
  decide +kernel
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tlr.values = true := by
  decide +kernel
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trl.values = true := by
  decide +kernel
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820trr.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 15403596777
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3f833f3cfc0fef0c8c3ef0f8cfe
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 16683596777
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f034ccdf337c3100c3c3030f00f1
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3c8c3e03fbc3f
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 20523596777
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0dfc37cf10fc7ff1f0c7f31f3f0ffcfff00f1
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c823tll c823tlr
noncomputable def c823trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e3cf83f2ffc8c3ef0cbf32f334fcdff37cf2
noncomputable def c823trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f0ff8ffe03f8cfef3fbffe
noncomputable def c823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c823trl c823trr
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823trl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trl.values = true := by
  decide +kernel
theorem c823trr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823trr.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c823trl c823trr (by decide +kernel) c823trl_closed c823trr_closed
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 21803596777
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eb8b35ad4d7ae201b3535eb88d9ad4d001ecd4e8b5eb38003615001e364e8b4007eb53a2d0000000ca04002ea74cdc7ace0000a04002800048c000000006016728000180000ac9d33700004e97281
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf5eb5a9c703d6366a71c0f5b35a9c70000c9d2efc007ea745e603d601b267c0006a74bbf03d7ad4e3480f58d938d203d6cd4e3480004e9979603d60000e080000009796001e0001698007b2745e6
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111223213389) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ad699ad0d9ad4e8c9d35a9b3531b2601b00018000), (unpackWindows 4 3 5 0x1e07adeb38000), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111223213389) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 23083596777
noncomputable def c825tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c825tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334f0dfc34ccdffc4c0dfcc40f1f3c7c0d
noncomputable def c825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c825tll c825tlr
noncomputable def c825trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3ef0f8f3e03cbcf2ff37c32fccbff2
noncomputable def c825trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c825trl c825trr
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c825t⟩
theorem c825tll_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tll.values = true := by
  decide +kernel
theorem c825tlr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tlr.values = true := by
  decide +kernel
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c825tll c825tlr (by decide +kernel) c825tll_closed c825tlr_closed
theorem c825trl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825trl.values = true := by
  decide +kernel
theorem c825trr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825trr.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c825trl c825trr (by decide +kernel) c825trl_closed c825trr_closed
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 7723636777
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfef0fbc3230f80fe33f7c3103c4c3c00c3c30f0f3cfd
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 20523636777
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0c40f133f4cfc00c3c3030f3cfc
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 1323676777
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0c40f133f40fc00c3c3030f30fc
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cc3e0fc8ff2ffc80fe
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 3883676777
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fe30f80fe0f3fcfdc3c4cfdf0c4030f0c0c3c03c7c32
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 7723676777
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f4c3df0f4f3d03c7cf1fff3c31fcc7ff1
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c830tll c830tlr
noncomputable def c830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcfbff230fbc3efcc80f23ff7ffdf0cbcf2
noncomputable def c830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcffff80cf33fbcfe3ff8ccf
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830trl.values = true := by
  decide +kernel
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830trr.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 10283676777
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcf0c7c3c00c3c3030f3cfc
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbc320ccbcfd3fc7c3d33f7ffd
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3e3fcbff230f833e
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff3f8ffefffbccf
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 14123676777
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f133f7cfd33f3cfc00c3c3030f3c31
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fef0f80fe33f8ffe
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 15403676777
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc0fef0c8c3e0ffc0f133f4c3c00c3c30f0c7cfd
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 16683676777
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef0f80fef3fbc3233f7cfdf0c4030f0c0c3c03c4c3e
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 20523676777
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40f1fff3c310fc4cfc0ff03f000c3c3030f0ffc
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffffe0ff8ffe0ffc0fe33f8c3ef0c83f2f0fbcfe
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 21803676777
noncomputable def c836tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26b380037958b4e000de5400056f92818b4e0000a04000000328100019be4a04002beb7de4000b7cdf791a728000180000000006016728000180000a00012326b38000281
noncomputable def c836tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66fb89600220001a980000009896045a0000e0a7d9800058e00015bee25a2d9e6f9bf59f679be6fd62d9d6f9bf5002237d6ed4008e6f9bb59f675be6fd7b358000382
noncomputable def c836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2738458942381) c836tll c836tlr
noncomputable def c836trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b3ee6f99de8b66fadfb98116e6f99de6cfb5be677bb3ed6f99de6cfb9be6779b3e8df59deecfa37d677a7d9806fed6ecfa000e6fa2d9806fed6045a37d6778116d6f99de
noncomputable def c836trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b3edf37ccfecfb7cdf33fb3ebeb7ccf00017cdf31db3ebeb7ccf045b7cdf33fb35806fa9f045a01bea7c008beb76ee8b677cdfb9a7d9df37ee600237cddbb80003eb7cc7
noncomputable def c836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2738510069478) c836trl c836trr
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1872203102654) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf35be6f9bbeb71bea01bc0018000), (unpackWindows 10 3 5 0x3b3eb67d9f6716cc008822decd7169e6b38000), c836t⟩
theorem c836tll_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tll.values = true := by
  decide +kernel
theorem c836tlr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tlr.values = true := by
  decide +kernel
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2738458942381) c836tll c836tlr (by decide +kernel) c836tll_closed c836tlr_closed
theorem c836trl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trl.values = true := by
  decide +kernel
theorem c836trr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836trr.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2738510069478) c836trl c836trr (by decide +kernel) c836trl_closed c836trr_closed
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1872203102654) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 23083676777
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcfd3ff7c32f0c40f100c3c3030f0cfd
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fef0f80fe33f8ffe
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 171908777
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb00d03370cdc0c40f100c0c3030f30f1
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f0fef00ccc3fcc8c3e0ccb3323cc80fe
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 171916777
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030f00f1
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc0330f80fec3f8303
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 171972777
noncomputable def c840tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1a740000281ab6b1edf2d36fac7b7cb400271edf2f2ad38071ea000000000600e828000180000a00016326f38071ea0
noncomputable def c840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4de0000e081378e3db9d6d5a0000e09b568e3db9d0000000ca05a74000389579d0000e255f568e3db9d
noncomputable def c840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2092722815617) c840tll c840tlr
noncomputable def c840trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1fb7f6f9dd67d5bdbe77581b7f6f9dd66edfdbe775800076f9dce0000002e65800980007ae7d5a000eb19b56f6f9dd6
noncomputable def c840trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9bce000100f6fa80716f6ab4e000100eaddc7b77e66ede38f6b79fb78e3dade00371eddf9b6fdc7b77e6
noncomputable def c840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117992315614) c840trl c840trr
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871171726) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3d8f6e01c40018000), (unpackWindows 17 3 5 0x6dfbab76006f6fad5b50026fdbdbb7836f04defab5b56bce869d1379ead38000), c840t⟩
theorem c840tll_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tll.values = true := by
  decide +kernel
theorem c840tlr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlr.values = true := by
  decide +kernel
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2092722815617) c840tll c840tlr (by decide +kernel) c840tll_closed c840tlr_closed
theorem c840trl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trl.values = true := by
  decide +kernel
theorem c840trr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trr.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117992315614) c840trl c840trr (by decide +kernel) c840trl_closed c840trr_closed
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871171726) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 171980777
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff103f73f1c3c43f13fc7cfcc0c4c3c00c0c3033f00f1
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc030ffb3fe3ffb0fe33fbc3ef0c8c3e03fbcfe
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 171996777
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030f00f1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc0330f80fec3f83c3
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 427844777
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00fc3e03f8cfe03c7c3200c0c3cf0f0c3e
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 491892777
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c303e003f8f00d000c0303c003c4f032
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 491972777
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0320c0f8f03dfc0f4f0323c3f3f0fc000c0303c0c3f000f1
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c33fe3cffbf3fe3c3fbf0fefc0f800fe0c3f803fe
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 491980777
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0f40fd33f40f10fc4cfc00c0c3c3ff0c3d
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00fcfe0ff8ffef0f80fefff7c3230f8cfe
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 491988777
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc03f0f80fe33fbc3df0c80f100c0c3c30f4c3e
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 8299844777
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f33fbc3e03fbcfe03c80f1f0c8c3c00c003cf0f0c3e
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 21099844777
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80f1f0c83f233f3cfc00c0c3c03f03fc
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3ff0fccff3ffbffe33fbcfe0ffbc03
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 1) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 747972777
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c8303e3c3f7f0fd3c0c8f3fcfcff0303c000c3f0300cff000f1
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffefc0cc0ffe0fff8fffe0cff8f3fe003f8f0fefc3fbf3fe
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 2) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 747980777
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43f133f7cfd33f0ffc00c3c3030f00f1
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfef0c8c3ef0fbcfe
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 1) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 747988777
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfe03f8cfe0ff8c3ef3f7c3203c4030f0c0c3c33f7c3e
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 811972777
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cbf032003c4f0fdfc3f4f3fcfcff0303c000c3f0300cff3f031
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffffbf03303ff83ffe3fff833fe3cff8f0fefc0f800fefc3fbf3fe
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 811980777
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f10fc4cfd33f0ffc00c3c3030f3c31
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cfcfe0ff8ffef0f80fefff7c3230f8cfe
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 811988777
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f7c3100c3c3030f00f1
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0f80fe33f83fe
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 1067844777
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3f80fe33f83fe30f80f1f0c8cfc00c0c3cf3f3c3e
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 1131972777
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0320c0f8f0fdfc3f4f0323cff3f3fc000c0303c0cff000f1
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffefc0cc0ffe0fff8fffe0cff8f3fe003f8f0fefc3fbf3fe
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 1131980777
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3ff00f100c0c3c33f03f1
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfef0c8c3ef0fbcfe
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 1131988777
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3f80fe33f83fe30fbcfdf0c80f100c0c3c33f7c3e
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 8939844777
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbcf2fcc80f2ffc80f13cf3f3cf0f003000f0c3c0cf3c32
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fc0f3c3cccfffcff33f3cfcfe03f8cfef0ccc0f
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 21739844777
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc320fc8c3e3ff3ffc00c0c3c0ff00f1
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0cccfff3fcffe33fbcfe0ffbffe
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 44164777
noncomputable def c862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffef3f80fe33f83fe30f80f1f0c8cfc00c0c3cf3f3c3e
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c862t⟩
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  decide +kernel
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 1324396777
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd0fc4ff1ffc4cfcf3f30f000c00f030f00f1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cffefff830f33fbcfe30fbc3e03f83fe
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 2604396777
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e03f8ccd00c0c3c03c7c32
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 3884396777
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f2ffc4ccdf3340f10fc4cfc00c0c3cf3f0ff1
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cffefff830f33fbcfe30fbc3e03f83fe
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 7724396777
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f830f30fbcf2ffc8f3ef0c8ccd3f34f3c00c0c3c03c7f32
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 10284396777
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cf80feffcbf32f3c8c3e00c8ccd3f34f3c00c0c3c03c7c32
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 15404396777
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0c3cf0f0cf1
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccfe30fbc3e03fbcfe
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 20524396777
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbfcdf0cbccd0fc4ccd3f34ffc33f3cfc3cf003003c0c3c03f00f1
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3ffbcfe0ffbffe03f8f3efcf8c3e0fcbff2f0f8cfe
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 21804396777
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f833f30fbcf2ffc8f3ef0c8ccd3f34f3c00c0c3c03c7f32
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 23084396777
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc80f2ff37ccd3f37c320fc4ffc03c4f3c00c0c3c33f0ccd
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ffff83fe3ff833f33fbf3e03fbc3effc8c3e3cfbcfe
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 1324476777
noncomputable def c872tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x197e4a040000003281000077e4a0400280ef8e46aed97e5f5173b65f97d4000afcbe39173b1df97d4002c77e5f51abb1df97d46aec001df500000000180000a000123000b00077d45cec001df5000b65f97d4
noncomputable def c872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ab5800099e000077c5a5800065f16969ae60000e080d580003825ae60000e0800000096966ad797e6b35ab59df9acd5cd677e6b35ab58007acd001a77e6ab4006e5f9aad5cd6001eb35735e5f9acd
noncomputable def c872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744861869) c872tll c872tlr
noncomputable def c872trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9ae603bf3680d580efcda5ae603bf368006bf2f5c69ae797e56f800680ef5c6000003bf3680d5e5f95be5ae677e56fa6b99df95be9ae6001d6f800680005a60356001d6f96b980075be035677e56f96b9e5f95be
noncomputable def c872trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3f35b379ae6fcd6cbc00000f5b370356fcd6cbd6b980f5b2f9ae603d6cbd6b9bf35b2f5cd6fcbe79973580ef9e66ad6fcbe79a6b9bf2fcda0356fcbf3696b9bf2fcda6ad603be7980d580f5b2f
noncomputable def c872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66256090) c872trl c872trr
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909264286) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x32fc9df97e5e03bc0038000), (unpackWindows 7 3 5 0x135cd6b9800d5cd606adab58000), c872t⟩
theorem c872tll_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tll.values = true := by
  decide +kernel
theorem c872tlr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tlr.values = true := by
  decide +kernel
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744861869) c872tll c872tlr (by decide +kernel) c872tll_closed c872tlr_closed
theorem c872trl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trl.values = true := by
  decide +kernel
theorem c872trr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872trr.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66256090) c872trl c872trr (by decide +kernel) c872trl_closed c872trr_closed
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909264286) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 3884476777
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e03f8cfd00c0c3c03c7c32
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 7724476777
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf80feffcbf32f3c8c3e3ff40f133f4c3c00c03303cf3c32
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 10284476777
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3cf80feffcbf32f3c8c3ef0c8cfd3ff4f3c00c0c3c03c4332
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 14124476777
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0cbcfc00c0c3c33f00f1
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe03f8cfef3f8ffe
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 15404476777
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3e03f8cfd00c0c3c03c7c32
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 16684476777
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f80fe33f83ff30fbcfdf0c80f100c0c3c33f7c3e
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 20524476777
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c3203c43f133f43fc3ff0c3c00c03f033f3ffc
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfe30fbc3e03f83fe
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 21804476777
noncomputable def c880tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ade001e715f9780079c5001a001e6b40069e759ad001b59d66b40000003281000079d4a0400280f3bd400000000600002800048c000b3acef500005675281
noncomputable def c880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ab7800089e7e5e00022780000009696000079dda58000567769603560000e096f880003827e5e79d6795ab7d6759e57e5f59d67972f88000382
noncomputable def c880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835996240357) c880tll c880tlr
noncomputable def c880trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ab780f3cd67e5e03cf3580d5d6757ce5bf359d5f3b2fcd6757ce035679d5f396fc9e757ce0356001df396fc80077cecbf2001df3b2fc9e757ce
noncomputable def c880trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16fcceb3abfcbf33aceafd6fc80f3abfcbf203ceafc0d5ceb3abf000003ceadc0004eb3ab77e5f3acf35800680f35de001b3acd7780d580f3abf
noncomputable def c880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1836046826710) c880trl c880trr
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744831910) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b3a9e759d6603cc0038000), (unpackWindows 7 3 5 0x197e56fcbf2f6ade00340d58000), c880t⟩
theorem c880tll_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tll.values = true := by
  decide +kernel
theorem c880tlr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tlr.values = true := by
  decide +kernel
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835996240357) c880tll c880tlr (by decide +kernel) c880tll_closed c880tlr_closed
theorem c880trl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trl.values = true := by
  decide +kernel
theorem c880trr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880trr.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1836046826710) c880trl c880trr (by decide +kernel) c880trl_closed c880trr_closed
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744831910) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 23084476777
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f7c323ff00f100c0c3c33f03f1
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fef0f80fe33f8ffe
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1708644777
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c7c32c3f03fccff333c3cf303c00c033030f00fc
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf03f83c3333fff230f83f233cbcf23fc8f3e
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part154
