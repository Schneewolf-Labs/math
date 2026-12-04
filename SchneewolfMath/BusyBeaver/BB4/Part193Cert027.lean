import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c2690M : Machine 4 := unpackMachine4 15620967397
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03f000c0ce0f3830333c4c3103c40cc00c000c33303f2
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 16260967397
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f133c4ccc00c300c0333c31
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf3f0ffc33f3383ce30cc333
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 15371399397
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f03383f200383ce03340f133c4ccc00c0c3030c4032
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 15371479397
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x320fc80fd33c7cf1c3f7c3103c4ccc00c0c30f3330f1
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333f3cfcc3fcf38fce0cff0ce333b00e3fc800e03383ce
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 15374575397
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f20f3833f03c4cf100c30303330c0d
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 15387479397
noncomputable def c2695tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd7799d000e01aefa12f480002810000000ca04003c33abc0000000006000038003614000fa86af00003e73abc0
noncomputable def c2695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194e08134c339ce904d39ce73a41349750ce900019d5e67413480037ad002a000d6c4134ea19ce9
noncomputable def c2695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70613405) c2695tll c2695tlr
noncomputable def c2695trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6a1a84e00270ce7498009e739d2604d202ea0f80099750d2600019d40e080000d7a3829a5e0017498009ea19d26
noncomputable def c2695trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x279ce937c009ea1a4df00270ce937c000006ca9f00019cea138000006bd569a5e000123c009806b4df
noncomputable def c2695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70494286) c2695trl c2695trr
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70583170) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce750ceb50d00bace730ce750c975000d600140018000), (unpackWindows 4 3 5 0x2734bc1348000), c2695t⟩
theorem c2695tll_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tll.values = true := by
  decide +kernel
theorem c2695tlr_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tlr.values = true := by
  decide +kernel
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70613405) c2695tll c2695tlr (by decide +kernel) c2695tll_closed c2695tlr_closed
theorem c2695trl_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695trl.values = true := by
  decide +kernel
theorem c2695trr_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695trr.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70494286) c2695trl c2695trr (by decide +kernel) c2695trl_closed c2695trr_closed
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70583170) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 15582567397
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0c0c03f03380f20fc83ce33c4c3103c4ccc00c0c0c3f30ff1
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 16222567397
noncomputable def c2697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7c3103c4cf1f330fcc00c3c0c3333fcc
noncomputable def c2697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc33330fc33f33383ce33c83f23fc8fce
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2697t⟩
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  decide +kernel
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 15403399397
noncomputable def c2698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f2f337cf13337c32c3c4c3103c4ccc00c3c30f330cf1
noncomputable def c2698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3fc0fcffefff833f0ff8cfef3f80fe30fbc3ec3fb3fe
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2698t⟩
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  decide +kernel
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 15403415397
noncomputable def c2699tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3331fcc3030ccfc0c4330c000c3f030fc030f30c
noncomputable def c2699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2fc0c8f0f2fc3c8f0cdfccc400f10c3c7f0cd
noncomputable def c2699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2699tll c2699tlr
noncomputable def c2699trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfe3c3fbf0fe033fbf33efc0f8333e3ccf830fe
noncomputable def c2699trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f0fcfc3fff0fff03fff3f803fe3c0fc0c3f
noncomputable def c2699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c2699trl c2699trr
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2699t⟩
theorem c2699tll_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tll.values = true := by
  decide +kernel
theorem c2699tlr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tlr.values = true := by
  decide +kernel
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2699tll c2699tlr (by decide +kernel) c2699tll_closed c2699tlr_closed
theorem c2699trl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699trl.values = true := by
  decide +kernel
theorem c2699trr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699trr.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c2699trl c2699trr (by decide +kernel) c2699trl_closed c2699trr_closed
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 15403439397
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4ccdf3340f100c3c303330cf1
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fef0f8cfef3f8ffe
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 15403479397
noncomputable def c2701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3fef0fccfe0fcbc3ef3fbcfd33c4cfdf0c4030f0c0ccc03c7c32
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2701t⟩
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  decide +kernel
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 15403495397
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0fbf03200fc8f0fd3cfc7f3f1fc3f430f1fcf3000f10cf300030fc0c030cc3cf3033f1
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfc033f3fffbfffe03cfc0ffe3cffbf3fe00ff830fe3c3fbf0fe0cff83ffe
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 15403519397
noncomputable def c2703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc3fef0f8cfe0cffc3233f7cfd03c4030f0c0ccc33c43f2
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2703t⟩
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  decide +kernel
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 15406575397
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff833ff034cf1f3c4ccc00c303003c43f2
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 15406615397
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df0c40f133c4ccc00c0c0cf030c31
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30ffc3f0cfc3fe03f8cfef3f803f
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 15406695397
noncomputable def c2706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc83fe0cfccf100c0ccc03c7c3d
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2706t⟩
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  decide +kernel
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 16897775397
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbccdc3c4ccdf0c8cccf33300c00c3c30f0300f1
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccff003300fff2cfc8ff2000fc03
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 17025775397
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334ccc03c4ccdc030c0c00c3c300033c0c
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc03f30ffc3f000cc03f0c8cf20fcbc03
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 17537775397
noncomputable def c2709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3ff0fcc3333c83f2f0cfccd03c4ccdf030030f0c300c3333c32
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2709t⟩
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  decide +kernel
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 17665775397
noncomputable def c2710tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3300cf03330c03c3cf000c3c30fcc3ff0
noncomputable def c2710tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff300f10fc73ccc330cccf330fcc
noncomputable def c2710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2710tll c2710tlr
noncomputable def c2710trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fcbf323f37fcdf0c8cf2
noncomputable def c2710trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfff33f0cc3333cccc3f
noncomputable def c2710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2710trl c2710trr
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710tll_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tll.values = true := by
  decide +kernel
theorem c2710tlr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tlr.values = true := by
  decide +kernel
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2710tll c2710tlr (by decide +kernel) c2710tll_closed c2710tlr_closed
theorem c2710trl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710trl.values = true := by
  decide +kernel
theorem c2710trr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710trr.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2710trl c2710trr (by decide +kernel) c2710trl_closed c2710trr_closed
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 17729775397
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33300f1033700c00c3c300033c0c
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0ccc3ff0fc033f0c8cf20fc8c33
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 16644991397
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cb0f13337ccd3333ccc00c3c30f0300f1
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33fffcb00e0fcb3f23fc8c3f
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 16660991397
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10337c0c00c0c30f0c0ccc
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0fc00ef0c8cf20fcb00e
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 16692991397
noncomputable def c2714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf030ff0ffc3cf000c3c3033c03f0
noncomputable def c2714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf34ccdf3340f1f330fccff303f1
noncomputable def c2714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2714tll c2714tlr
noncomputable def c2714trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff2ffcbcf2ff37c3233c83f2
noncomputable def c2714trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fc3f83fecffbc3f
noncomputable def c2714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2714trl c2714trr
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2714t⟩
theorem c2714tll_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tll.values = true := by
  decide +kernel
theorem c2714tlr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tlr.values = true := by
  decide +kernel
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2714tll c2714tlr (by decide +kernel) c2714tll_closed c2714tlr_closed
theorem c2714trl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714trl.values = true := by
  decide +kernel
theorem c2714trr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714trr.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2714trl c2714trr (by decide +kernel) c2714trl_closed c2714trr_closed
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 16641799397
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf23337ccd30cbccc03c7c0c00c3c3033330f1
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33fffcb03f0fcb3f23fc8c3f
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 16705815397
noncomputable def c2716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff0f033f3000c3c300cc3cf0
noncomputable def c2716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334fccfc30cccf333fcc
noncomputable def c2716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2716tll c2716tlr
noncomputable def c2716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c8f32ff34c32f0cbf32
noncomputable def c2716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fffc800300ffc3f
noncomputable def c2716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2716trl c2716trr
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716tll_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tll.values = true := by
  decide +kernel
theorem c2716tlr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tlr.values = true := by
  decide +kernel
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2716tll c2716tlr (by decide +kernel) c2716tll_closed c2716tlr_closed
theorem c2716trl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716trl.values = true := by
  decide +kernel
theorem c2716trr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716trr.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2716trl c2716trr (by decide +kernel) c2716trl_closed c2716trr_closed
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 16769815397
noncomputable def c2717tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3033c0c0c33cf000c3c30fcc3ff0
noncomputable def c2717tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd0cc40f13337fcc3333ccc3f30031
noncomputable def c2717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2717tll c2717tlr
noncomputable def c2717trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c8cf2f3c8f32ff34c32f0cbf32
noncomputable def c2717trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fffc800300ffc3f
noncomputable def c2717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2717trl c2717trr
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2717t⟩
theorem c2717tll_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tll.values = true := by
  decide +kernel
theorem c2717tlr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tlr.values = true := by
  decide +kernel
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2717tll c2717tlr (by decide +kernel) c2717tll_closed c2717tlr_closed
theorem c2717trl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717trl.values = true := by
  decide +kernel
theorem c2717trr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717trr.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2717trl c2717trr (by decide +kernel) c2717trl_closed c2717trr_closed
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 16833815397
noncomputable def c2718tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c2718tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337fcc03c40cd3333ccc0c30f0cfc30fcc
noncomputable def c2718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2718tll c2718tlr
noncomputable def c2718trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83323ccbf3200c8c320f34fcdff37c32
noncomputable def c2718trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f000c03f0fc8ff2ffc8c3f
noncomputable def c2718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2718trl c2718trr
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2718t⟩
theorem c2718tll_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tll.values = true := by
  decide +kernel
theorem c2718tlr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tlr.values = true := by
  decide +kernel
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2718tll c2718tlr (by decide +kernel) c2718tll_closed c2718tlr_closed
theorem c2718trl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718trl.values = true := by
  decide +kernel
theorem c2718trr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718trr.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2718trl c2718trr (by decide +kernel) c2718trl_closed c2718trr_closed
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 17025815397
noncomputable def c2719tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33c0c0c33cf000c3c30fcc3ff0
noncomputable def c2719tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337fcc3333ccc3f300f1
noncomputable def c2719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2719tll c2719tlr
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f000c03ff0fcff2f3c83f2fcc8c32f0c8f3233cbff2
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2719t⟩
theorem c2719tll_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tll.values = true := by
  decide +kernel
theorem c2719tlr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tlr.values = true := by
  decide +kernel
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2719tll c2719tlr (by decide +kernel) c2719tll_closed c2719tlr_closed
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 17089815397
noncomputable def c2720tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3033c0c0c33cf000c3c30fcc3ff0
noncomputable def c2720tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13337fcc3333ccc3f30031
noncomputable def c2720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2720tll c2720tlr
noncomputable def c2720trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c8cf2f3c8f32ff34c32f0cbf32
noncomputable def c2720trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fffc800300ffc3f
noncomputable def c2720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2720trl c2720trr
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720tll_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tll.values = true := by
  decide +kernel
theorem c2720tlr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tlr.values = true := by
  decide +kernel
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2720tll c2720tlr (by decide +kernel) c2720tll_closed c2720tlr_closed
theorem c2720trl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720trl.values = true := by
  decide +kernel
theorem c2720trr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720trr.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2720trl c2720trr (by decide +kernel) c2720trl_closed c2720trr_closed
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 17153815397
noncomputable def c2721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c2721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff300f10337ccc3c33f0c3330fcc
noncomputable def c2721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2721tll c2721tlr
noncomputable def c2721trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233c8c323f37fcd00cbc32
noncomputable def c2721trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f3fcbff2000cc3f
noncomputable def c2721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2721trl c2721trr
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2721t⟩
theorem c2721tll_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tll.values = true := by
  decide +kernel
theorem c2721tlr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tlr.values = true := by
  decide +kernel
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2721tll c2721tlr (by decide +kernel) c2721tll_closed c2721tlr_closed
theorem c2721trl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721trl.values = true := by
  decide +kernel
theorem c2721trr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721trr.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2721trl c2721trr (by decide +kernel) c2721trl_closed c2721trr_closed
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 17217815397
noncomputable def c2722tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33c0c0c33cf000c3c30fcc3ff0
noncomputable def c2722tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337fcc3333ccc3f300f1
noncomputable def c2722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2722tll c2722tlr
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f000c03ff0fcff2f3c83f2fcc8c32f0c8f3233cbff2
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722tll_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tll.values = true := by
  decide +kernel
theorem c2722tlr_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tlr.values = true := by
  decide +kernel
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2722tll c2722tlr (by decide +kernel) c2722tll_closed c2722tlr_closed
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 17345815397
noncomputable def c2723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c2723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff300f10337ccc3c33f0c3330fcc
noncomputable def c2723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2723tll c2723tlr
noncomputable def c2723trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fcc8cf2f3cbc323f37fcd30c8f32
noncomputable def c2723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fffc803300ffc3f
noncomputable def c2723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2723trl c2723trr
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723tll_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tll.values = true := by
  decide +kernel
theorem c2723tlr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tlr.values = true := by
  decide +kernel
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2723tll c2723tlr (by decide +kernel) c2723tll_closed c2723tlr_closed
theorem c2723trl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trl.values = true := by
  decide +kernel
theorem c2723trr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trr.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2723trl c2723trr (by decide +kernel) c2723trl_closed c2723trr_closed
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 17473815397
noncomputable def c2724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33c0c0c33cf000c3c30fcc3ff0
noncomputable def c2724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337fcc3333ccc3f300f1
noncomputable def c2724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2724tll c2724tlr
noncomputable def c2724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f00cc03ff0fcff2f3c83f2fcc8c32f0c8f3233cbff2
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2724t⟩
theorem c2724tll_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tll.values = true := by
  decide +kernel
theorem c2724tlr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tlr.values = true := by
  decide +kernel
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2724tll c2724tlr (by decide +kernel) c2724tll_closed c2724tlr_closed
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tr.values = true := by
  decide +kernel
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 17665815397
noncomputable def c2725tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc3c0c0c300f000c3c30fcc3cf0
noncomputable def c2725tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3343f13337fcc3333ccc3f300f1
noncomputable def c2725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2725tll c2725tlr
noncomputable def c2725trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c8f32ff34c32f0cbf32
noncomputable def c2725trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fffc803300ffc3f
noncomputable def c2725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2725trl c2725trr
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2725t⟩
theorem c2725tll_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tll.values = true := by
  decide +kernel
theorem c2725tlr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tlr.values = true := by
  decide +kernel
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2725tll c2725tlr (by decide +kernel) c2725tll_closed c2725tlr_closed
theorem c2725trl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trl.values = true := by
  decide +kernel
theorem c2725trr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725trr.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2725trl c2725trr (by decide +kernel) c2725trl_closed c2725trr_closed
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 17729815397
noncomputable def c2726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33c0c0c33cf000c3c30fcc3ff0
noncomputable def c2726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337fcc3333ccc3f300f1
noncomputable def c2726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2726tll c2726tlr
noncomputable def c2726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f00cc03ff0fcff2f3c83f2fcc8c32f0c8f3233cbff2
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2726t⟩
theorem c2726tll_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tll.values = true := by
  decide +kernel
theorem c2726tlr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tlr.values = true := by
  decide +kernel
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2726tll c2726tlr (by decide +kernel) c2726tll_closed c2726tlr_closed
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  decide +kernel
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 17793815397
noncomputable def c2727tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3033c0c0c33cf000c3c30fcc3ff0
noncomputable def c2727tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337fcc3333ccc3f300f1
noncomputable def c2727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2727tll c2727tlr
noncomputable def c2727trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbf3230cbc323cc80f2
noncomputable def c2727trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fffc803300ffc3f
noncomputable def c2727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2727trl c2727trr
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2727t⟩
theorem c2727tll_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tll.values = true := by
  decide +kernel
theorem c2727tlr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tlr.values = true := by
  decide +kernel
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2727tll c2727tlr (by decide +kernel) c2727tll_closed c2727tlr_closed
theorem c2727trl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727trl.values = true := by
  decide +kernel
theorem c2727trr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727trr.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2727trl c2727trr (by decide +kernel) c2727trl_closed c2727trr_closed
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 17857815397
noncomputable def c2728tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cf03030c3c33cf000c3c30fcc3ff0
noncomputable def c2728tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff37ccd3f340f1f330fccff30ccd
noncomputable def c2728tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2728tll c2728tlr
noncomputable def c2728trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf2f0c8f32fccbcf2
noncomputable def c2728trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f03cc3f300ffc3f
noncomputable def c2728tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2728trl c2728trr
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2728t⟩
theorem c2728tll_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tll.values = true := by
  decide +kernel
theorem c2728tlr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tlr.values = true := by
  decide +kernel
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2728tll c2728tlr (by decide +kernel) c2728tll_closed c2728tlr_closed
theorem c2728trl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728trl.values = true := by
  decide +kernel
theorem c2728trr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728trr.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2728trl c2728trr (by decide +kernel) c2728trl_closed c2728trr_closed
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 16641823397
noncomputable def c2729tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2729tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c340f13f33fcc00c400d
noncomputable def c2729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2729tll c2729tlr
noncomputable def c2729trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8f32fcc80f2ff34c323337ccd3f37c32
noncomputable def c2729trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f0fc8ff2ffc8c3f
noncomputable def c2729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2729trl c2729trr
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2729t⟩
theorem c2729tll_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tll.values = true := by
  decide +kernel
theorem c2729tlr_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tlr.values = true := by
  decide +kernel
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2729tll c2729tlr (by decide +kernel) c2729tll_closed c2729tlr_closed
theorem c2729trl_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729trl.values = true := by
  decide +kernel
theorem c2729trr_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729trr.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2729trl c2729trr (by decide +kernel) c2729trl_closed c2729trr_closed
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 16702631397
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f033fc333e0c3c803f20c0fc00f13c334f00c000c3f0300c330f032
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 16641839397
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff3c83f2f0ffc323337ccd3330030f0c3c0c03c4cf2
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 16654663397
noncomputable def c2732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf2f3f7c3d33f4c3203c7cccf0c7c0c00c3c3033330f1
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccfcccef338ff20fcb3f2ffcb03f
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2732t⟩
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 16661063397
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fd3c3f7f0fd003c430ccfc0c7f03d3cc30f00c0cc30f0f0000c3f030fc3c3f30c
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3f0fffc3f030fff0ce0c0fc3c3f00fcbf3320c3c83332fcff4f0323ccc8f0ce
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 16670663397
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd3333c3100c3c30f0300f1
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffccef3c83f23338c3f
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 16686663397
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f4ccc00c3c30f033c31
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0fccfef0c8cf20fcbcfe
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 16693063397
noncomputable def c2736tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cc3c333f0cc0cf33f00c000c3f0303c03030cc
noncomputable def c2736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8f032fc0c8f0fdfc0c400f1fc0f7f0fd
noncomputable def c2736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2736tll c2736tlr
noncomputable def c2736trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f3c3fbf0fe0c0fcf3f2fc3c803f20cfcbf3f2
noncomputable def c2736trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f00cfc333f3ccfc0f3f
noncomputable def c2736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2736trl c2736trr
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2736t⟩
theorem c2736tll_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tll.values = true := by
  decide +kernel
theorem c2736tlr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tlr.values = true := by
  decide +kernel
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2736tll c2736tlr (by decide +kernel) c2736tll_closed c2736tlr_closed
theorem c2736trl_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736trl.values = true := by
  decide +kernel
theorem c2736trr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736trr.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2736trl c2736trr (by decide +kernel) c2736trl_closed c2736trr_closed
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 16702663397
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd3333c3100c3c30f0300f1
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfc3ff3ffcc3f0fc8cfef3fbc3f
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 16661071397
noncomputable def c2738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f7c0c00c3c303030ccc
noncomputable def c2738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0ffc0ef0c8cf20fc803f
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2738t⟩
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  decide +kernel
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 16693071397
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfdf3f4ccc00c3c30f033ccc
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3c83f2f0fbc3f
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 16641879397
noncomputable def c2740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f0cfc3f2f0c8cf230fc0f133f7c0c00c3c303333cfd
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2740t⟩
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  decide +kernel
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 16641895397
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c8f032fc0c8f0fdfcf3000f1fc3f433cc3c333f0ccfc0300030fc0c0f00c0c330f3cc
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfff33f0ccfcf33f03cfff03f0c0fcf03f3cfcbf0f200fc833f2fcfc8033f
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 16641903397
noncomputable def c2742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c43f133f7ccc3f33c0c00c3c303333fcc
noncomputable def c2742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc3f23fc8cf2fff7c32f3cbff2
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2742t⟩
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  decide +kernel
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 16670711397
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc8f0f2fc3cbf032fc3f4f0320c3c800f13c333f0ccfc0300030fc0c0f00c0c330f0fd
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcfc3f3f3fcfff33f0ccfcf33f03cfff03f0c0fcf03f3cf38f3f2fcfc833cefcf38033f
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 16702711397
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03ffc33fe0c3c803f20c0fc00f13c3f4f00c000c3f0300c330f032
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 2) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 16654719397
noncomputable def c2745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f3c83f2f0cbcfd30c8cf2c3c7ccc03c7c0c00c3c303330cfd
noncomputable def c2745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcf3ffcff3ff0cfcc3ff0ffcceffc8ccec0ff33f
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2745t⟩
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  decide +kernel
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 16670719397
noncomputable def c2746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbcfdf0c8cf233300f100c3c30f030cfd
noncomputable def c2746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff0fc33f333bcce30fcf3f
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2746t⟩
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tl.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tr.values = true := by
  decide +kernel
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 16677119397
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdf0c8ccc00c3c30f0300f1
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3f33fbcfe30fc33f
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 16680319397
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cbc3d33f7cfd3333c3100c3c30f0300f1
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0f8cfef3f833f
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 16683519397
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdf0c8ccc00c3c30f0300f1
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfc3ff3ffcc3ff0f8cfef3fbc3f
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 16686719397
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdf0c8ccc00c3c30f0300f1
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3f33fbcfe30fc33f
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 16693119397
noncomputable def c2751tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cc3c333f0cc0cf33f00c000c3f0303c03030cc
noncomputable def c2751tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c3c8f0f2fc3c8f032003c4f0fdfc3f7f032
noncomputable def c2751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c2751tll c2751tlr
noncomputable def c2751trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f3c0fff03f00cfff0fe3cfcbf3f23c3f8303f
noncomputable def c2751trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcff3ffccfc0f3f0fcffff3f
noncomputable def c2751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62271) c2751trl c2751trr
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2751t⟩
theorem c2751tll_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tll.values = true := by
  decide +kernel
theorem c2751tlr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tlr.values = true := by
  decide +kernel
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c2751tll c2751tlr (by decide +kernel) c2751tll_closed c2751tlr_closed
theorem c2751trl_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trl.values = true := by
  decide +kernel
theorem c2751trr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751trr.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62271) c2751trl c2751trr (by decide +kernel) c2751trl_closed c2751trr_closed
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 2) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 16699519397
noncomputable def c2752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2f0c8cfdf3f4cf2ff33ccc3f33c0c00c3c3033300f1
noncomputable def c2752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffffcfc33f3cfc3ff30fcffefffbcfeffc8cfe0ffbc3f
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2752t⟩
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  decide +kernel
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 16702719397
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdf0c8ccc00c3c30f0300f1
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3f33fbcfe30fc33f
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 18004967397
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccccf3300ccc330ccccc30f000c30300cc33f0
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf03330cfc30fc83ce03c4cf13fc4c03
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 18008167397
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc3f330cccc30f0c33333f0c03333000c3030c3c0c0c
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c0ccc33f0c3f20f38ff103c4cf103c8c03
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 18036967397
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f330cc33333cc0fc33f000c3030c3c300c
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf03330cfc30fc83fe33c43f13fc4c03
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 18040167397
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ccccf30fcccfc300c00c3030c3c30cc
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0ccc33f0c3fe0fc4ff10fc8c03
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 18049775397
noncomputable def c2758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcc3ffc8cc30cff3f2c0343f203c40303333cccc3c4ff2
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2758t⟩
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  decide +kernel
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 18049815397
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30cff30d03343f233300f100c0c300cc300d
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 18049895397
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccc33f0f3fdc3f43fd0fc83f13f300f13fc003033c03f0333303d
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 18116967397
noncomputable def c2761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcc3c038cc30cfcff20fcb3f203c40303333cccc3c7ff2
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2761t⟩
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  decide +kernel
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 18168167397
noncomputable def c2762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f330cfc30ffb03ec3fb3fe3fc4cf10fc4fcc00c0ccc03c43f2
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2762t⟩
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  decide +kernel
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 18174567397
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33fc0f8cc303c403033303f2
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 18625815397
noncomputable def c2764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c2764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdff300f10337ccc3c33f0c3330fcc
noncomputable def c2764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2764tll c2764tlr
noncomputable def c2764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0ccf33fccc0333f37fcd0fc8c33
noncomputable def c2764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f3fcfff300ffc3f
noncomputable def c2764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2764trl c2764trr
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2764t⟩
theorem c2764tll_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tll.values = true := by
  decide +kernel
theorem c2764tlr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tlr.values = true := by
  decide +kernel
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2764tll c2764tlr (by decide +kernel) c2764tll_closed c2764tlr_closed
theorem c2764trl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764trl.values = true := by
  decide +kernel
theorem c2764trr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764trr.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2764trl c2764trr (by decide +kernel) c2764trl_closed c2764trr_closed
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 18625823397
noncomputable def c2765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d3037c0d0c340f13f33fcc00c400d
noncomputable def c2765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2765tll c2765tlr
noncomputable def c2765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccc33f0ccf33ff340f23337ccd3f343f2
noncomputable def c2765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff3ccff3ffccc3f
noncomputable def c2765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2765trl c2765trr
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765tll_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tll.values = true := by
  decide +kernel
theorem c2765tlr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tlr.values = true := by
  decide +kernel
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2765tll c2765tlr (by decide +kernel) c2765tll_closed c2765tlr_closed
theorem c2765trl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765trl.values = true := by
  decide +kernel
theorem c2765trr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765trr.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2765trl c2765trr (by decide +kernel) c2765trl_closed c2765trr_closed
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 18625895397
noncomputable def c2766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4cfdff303cc3f300f13330ff0f030cf000c3c300fc3ccc
noncomputable def c2766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3fffccc3f0cfccf3f3cfc330ff43f20cccff3
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  decide +kernel
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 18625903397
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c43f133f7ccc3f33c0c00c3c303333fcc
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cffcf33fcfc33fff43f233cfff3
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 18689895397
noncomputable def c2768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f0fc8cf303c40303333c3d
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2768t⟩
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  decide +kernel
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 18689903397
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33ccff3fff43fd3ff43f233f43f1f0f4fcc00c0ccc03c7cfd
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 18804967397
noncomputable def c2770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33ff0f8cf303c403033303f2
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2770t⟩
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  decide +kernel
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 18811367397
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc33ffff83fe3ff8cf333f83f2f0f8fcc00c0ccc03c7cfe
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 24516967397
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfc00e0fc43f20c38ccc3f300f000c03300fc00f1
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 24520167397
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0c383f200380c303c40310cc4f0c00c0c0c33300f2
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 25204967397
noncomputable def c2774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f23f33fcc03c4cccf333f0c00c3c0c03303cc
noncomputable def c2774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f330fc33f3ff833330f8f3e33f80f3
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tl.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tr.values = true := by
  decide +kernel
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 78591437
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcb00ecfcbccd0fc8ff2c3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 142591437
noncomputable def c2776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f003103c7c3c00c3c3030f0cfc
noncomputable def c2776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcbff2c0383f2f3340f2c3cb3f2
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2776t⟩
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tl.values = true := by
  decide +kernel
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tr.values = true := by
  decide +kernel
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 206591437
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf0f0cfc00c0c30f0c3cfc
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc800ec03b3f2f3340320fc8ff2
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 270591437
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcb00ecfcbccd0fc8ff2c3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 462591437
noncomputable def c2779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13334031c0c40f1f0f0cfc00c3c3030f3cfc
noncomputable def c2779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff2ffcb00ef3c83f203cb0f233cb3f2
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2779t⟩
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tl.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tr.values = true := by
  decide +kernel
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 526591437
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf0f0cfc00c0c30f0c3cfc
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff2003b00e0fcb3f2f334032c0c8ff2
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 718591437
noncomputable def c2781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3f00f1c3c7c3c00c0c30f0c0cfc
noncomputable def c2781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc800ec03b3f23337ccd0fc8ff2
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2781t⟩
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  decide +kernel
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 846591437
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff2c03b3f230c83f23fc8ccd03c70f133f0030f0c3c3cf3f3ccd
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 910591437
noncomputable def c2783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4cfc00c3c30f0f3cfc
noncomputable def c2783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330cfff20fcb3f23fcb00e
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2783t⟩
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  decide +kernel
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 1102591437
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffcb00ecfcbccd0fc8ff2c3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 1166591437
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3f00f1c3c7c3c00c3c3030f0cfc
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff2c03b3f203cb0f20fc8ff2
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 286591437
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334cfc00c3c30f0f3cfc
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300f00ecfc8ff2ffc8003
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 414591437
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c3c33f003c00c0c30f0c0c3c
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003300c00e3337ccd0fcb00e
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 478591437
noncomputable def c2788tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03cfccc0303ccccc3fc300ccc0f330cf0c3f0300f0c33030000c030303c0c0fc30
noncomputable def c2788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334cccd0c33400cd30334f0cd000340c31003c400313f0f030fc0c0c4300d
noncomputable def c2788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c2788tll c2788tlr
noncomputable def c2788trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3038cc0ef003b000e300380c0e00fc8cc32003c8c0323f3340032030c8000e
noncomputable def c2788trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f00c03033300cf0030300c3c033000c00ce0000cc30e00c3b030ef0c383003
noncomputable def c2788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c2788trl c2788trr
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c2788t⟩
theorem c2788tll_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tll.values = true := by
  decide +kernel
theorem c2788tlr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tlr.values = true := by
  decide +kernel
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c2788tll c2788tlr (by decide +kernel) c2788tll_closed c2788tlr_closed
theorem c2788trl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trl.values = true := by
  decide +kernel
theorem c2788trr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trr.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c2788trl c2788trr (by decide +kernel) c2788trl_closed c2788trr_closed
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 926591437
noncomputable def c2789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfccd0fcb00e33f00f100c3c30f0f0ccd
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2789t⟩
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  decide +kernel
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 1054591437
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc330fc8ccdf33700ef3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 1118591437
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33c0383f2003803333340f10337c3c00c3c3033f3ccd
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 174591437
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc0c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300fff2c0fb3f233cbcf20fc8ff2
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 238591437
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf0f0cfc00c0c30f0c3cfc
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03ffc803ec0fb3f2f3370320fc8ff2
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 302591437
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4cfc00c3c30f0f3cfc
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00fff20fcb3f23fcb03e
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 430591437
noncomputable def c2795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cfcf3f00f100f303c00c0c30f0c3c3c
noncomputable def c2795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fff200fb03e0fcb3f2c334ccdf334ff2
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2795t⟩
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795tl.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795tr.values = true := by
  decide +kernel
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 494591437
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300d03340f1c3c400df0f0cfc00c0c30f0c3cfc
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fff200fb03e0fcb3f23337ccd00c8ff2
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 558591437
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c03ec0f8ff20fcb3f2ffc8ccd03c70f133f0030f0c3c3cf3f3ccd
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 750591437
noncomputable def c2798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33ffcb03ecfcbccd0fc8ff2c3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2798t⟩
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  decide +kernel
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 878591437
noncomputable def c2799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfff2c0fb3f2f0c83f23fc8ccd03c70f133f0030f0c3c3cf3f3ccd
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2799t⟩
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  decide +kernel
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 942591437
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03e30ccff20fcb3f2ffc8ccd03c70f133f0030f0c3c3cf3f3ccd
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 1070591437
noncomputable def c2801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c3f0cfcf3f3c3c00c3c3030f00fc
noncomputable def c2801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfff2c0fb3f23337ccd0fc8ff2
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2801t⟩
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  decide +kernel
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 1134591437
noncomputable def c2802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334cfc00c3c30f0f3cfc
noncomputable def c2802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0f8ff2f3343f2cfcbff2
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2802t⟩
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  decide +kernel
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 446591437
noncomputable def c2803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c2803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc0cf0f3cfcf3cfc
noncomputable def c2803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2803tll c2803tlr
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0c3c33f0ccc30ffb3fef30c0fec0fb33eff37ccd0f34fcd0fcb0fe
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2803t⟩
theorem c2803tll_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tll.values = true := by
  decide +kernel
theorem c2803tlr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tlr.values = true := by
  decide +kernel
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2803tll c2803tlr (by decide +kernel) c2803tll_closed c2803tlr_closed
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 510591437
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c340f1c3c430df0f0cfc00c3c3030f3cfc
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cff2ffcb03ec3c83f23337ccd03cb3f2
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 1086591437
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0f8cf3f3340f133343f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 1150591437
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd03c43f13337cfc3ff3c3c00c3c3033f3ffc
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fcf0fe0ffb03eff343f203fb3fe
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 1281799437
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcb00fcfcbccd0fc8ff2c3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 2561799437
noncomputable def c2808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f003103c7c3c00c3c3030f0cfc
noncomputable def c2808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cff2ffc83f2f3340f2c3cb3f2
noncomputable def c2808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2808tl c2808tr
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2808t⟩
theorem c2808tl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tl.values = true := by
  decide +kernel
theorem c2808tr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tr.values = true := by
  decide +kernel
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2808tl c2808tr (by decide +kernel) c2808tl_closed c2808tr_closed
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 3841799437
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3f00f1c3c7c3c00c0c30f0c0cfc
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2003c3f23337ccd00cb3f2
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 5185799437
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc8003cfcbccd0fc8ff2c3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 5313799437
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf0f0cfc00c0c30f0c3cfc
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8003003f3f2f3340320fc8ff2
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 5569799437
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13334031c0c40f1f0f0cfc00c3c3030f3cfc
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffc8003f3c83f203cb0f233cb3f2
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 5953799437
noncomputable def c2813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff200cf3f230c83f23fc8ccd03c70f133f0030f0c3c3cf3f3ccd
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2813t⟩
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  decide +kernel
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 6209799437
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc8033cfcbccd0fc8ff2c3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 7681799437
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3337ccd0fc8cfc03c7c3000c0c30f0f00cd
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 11905799437
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c3c33f003c00c0c30f0c0c3c
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc03003c0033337ccd0fc8c03
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 12545799437
noncomputable def c2817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cf00f0fc8ccdf334c33f3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2817t⟩
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  decide +kernel
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 12609799437
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f30cc3f200cfc3333340f10337c3c00c3c3033f3ccd
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 15364999437
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10337cfc30c40f100f3c3c00c0c30f0c0cfc
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0cec33803fcfc8ff23337ccd0fcbff2
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 15371399437
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc334c3103c70f1f0f0cfc00c0c30f0c3cfc
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc00e033b0cecfc8ff2f3340320fcbff2
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 15374599437
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0ce00ffff20fcb3f23fc80ce
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 15396999437
noncomputable def c2822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f0c3103c7c3c00c3c3030f0cfc
noncomputable def c2822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0fec3f8ff2f3343f2cfcbff2
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2822t⟩
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  decide +kernel
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 15403399437
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 15406599437
noncomputable def c2824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c3103c70f133f3cfc00c3c30f0f0c31
noncomputable def c2824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfec0fcc3f03fb0fecfc8ff2ffc8cfe
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2824t⟩
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tl.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824tr.values = true := by
  decide +kernel
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 15412999437
noncomputable def c2825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcdcc334f0cdc03c73031003c430cd0c3f0f3f03c0f033f0000c3f030ccfc330fc
noncomputable def c2825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ff00fff03ff300fcc0fef03fbc03f30fc803f2c0fc83fcd33f37cfcdcff37c3f2
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2825t⟩
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tl.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tr.values = true := by
  decide +kernel
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 15419399437
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c4cfc00c3c30f0f3cfc
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0fec3f8ff2f3343f2cfcbff2
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 16641799437
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3fcbff20fcbccd30cb3f2c3c7cfc03c7c3c00c3c3033f0ccd
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 18113799437
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdf0f0cfc00c0c30f0c3cfc
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8c0300ff3f2f3370320fc8ff2
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 18369799437
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700dc0c40f1c3c4cfcf3f0c3c00c3c30f0f0031
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300f03f3fcbff2000fcf20fcb0f2f3340f233cb3f2
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 18753799437
noncomputable def c2830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffff230cf3f2f0c83f23fc8ccd03c70f133f0030f0c3c3cf3f3ccd
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2830t⟩
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  decide +kernel
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 20481799437
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf0f0cfcf3f03f03fc0cf000c3c30f3c3ff0
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcfcdff37ccd0fc4ccd0f343f2
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 21768199437
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f133c7cf133f3cfc00c3c30f0f00f1
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff3ce3f3bfce3fcbff2f3343f2cfc83ce
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 21790599437
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c430fc0f3f000f1fffc0f03c000c3f030fcfc0ff3c
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc03f03cffc3ff00fc833ce3ffc4f0cd3ff343fce
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 21800199437
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb03f0ffbccd0fc8ffef3c40f133c7c3c00c3c3033f0ccd
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 21822599437
noncomputable def c2835tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf3dbfb5cbcccf6fed72f37998000dac3cf605d72f333d8175cbc01e60001230003800399400000000600f348000180ccf60000600003d5f7994
noncomputable def c2835tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xde66002eac400055f728101e6000d894079800bab1de66babf7d3799f6afdf49ef357f6750079aeafddc01e7dabf7700000003281
noncomputable def c2835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2730659723732) c2835tll c2835tlr
noncomputable def c2835trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x27bcbfb57ce3cd8000163c00381757ce9ef205d5f38003bfb57cede6757c59b40000065382de6757f6ac7799800366d01e757c59b40003ee5382
noncomputable def c2835trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xccf7dabe39cf3daeaf8e7ccf6babe39cf3df6af8e7ccd8babfb1cf3676afec70000babee7c00076afb9f3cd8babfb1f33676afec7
noncomputable def c2835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3519188829583) c2835trl c2835trr
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32705075889) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x55fdabeefed40baf6af5d5e002c0018000), (unpackWindows 7 3 5 0x199ecf3dcf79de6603cc0038000), c2835t⟩
theorem c2835tll_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tll.values = true := by
  decide +kernel
theorem c2835tlr_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tlr.values = true := by
  decide +kernel
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2730659723732) c2835tll c2835tlr (by decide +kernel) c2835tll_closed c2835tlr_closed
theorem c2835trl_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835trl.values = true := by
  decide +kernel
theorem c2835trr_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835trr.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3519188829583) c2835trl c2835trr (by decide +kernel) c2835trl_closed c2835trr_closed
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 2) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32705075889) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 24705799437
noncomputable def c2836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c2836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc0cf0f3cfcf3cfc
noncomputable def c2836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2836tll c2836tlr
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff33fff0f03f03fc3c3330fcc3ff37ccd0f34fcd0fc8fc3
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2836t⟩
theorem c2836tll_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tll.values = true := by
  decide +kernel
theorem c2836tlr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tlr.values = true := by
  decide +kernel
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2836tll c2836tlr (by decide +kernel) c2836tll_closed c2836tlr_closed
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 25345799437
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33cfcf3f3340f133343f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
