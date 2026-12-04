import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c2741M : Machine 4 := unpackMachine4 22536317207
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3f4cfdf3f703d30f40310003c000fc7c3d
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcff303fccff3f38cf3fff4c3233383f3
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 22600317207
noncomputable def c2742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70310003c0000c43f1
noncomputable def c2742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bffd30cb3fdf0f70fd0ff4ffd
noncomputable def c2742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2742tll c2742tlr
noncomputable def c2742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcccf3f338fceff3bcf3
noncomputable def c2742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2742trl c2742trr
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2742t⟩
theorem c2742tll_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tll.values = true := by
  decide +kernel
theorem c2742tlr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tlr.values = true := by
  decide +kernel
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2742tll c2742tlr (by decide +kernel) c2742tll_closed c2742tlr_closed
theorem c2742trl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742trl.values = true := by
  decide +kernel
theorem c2742trr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742trr.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2742trl c2742trr (by decide +kernel) c2742trl_closed c2742trr_closed
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 22664317207
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70fd33f73fd0fc703d0003c0000c4c3d
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcff33338fce33cfc3f
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 22856317207
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3f33fccfce30c8cce33cc3fd30f70fd0fc4000f000031c0f73fd
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 22984317207
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fcc0ff3f38c323338cf3c3f703d30f40310003c000fc73fd
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 21899517207
noncomputable def c2746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03bffd00c8c320ff73fdf0f40fdc3f4ffd
noncomputable def c2746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2746tll c2746tlr
noncomputable def c2746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ffce030f0c30f3b3cec338ccef338fce
noncomputable def c2746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcf0cfc3ff0ccff
noncomputable def c2746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2746trl c2746trr
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2746t⟩
theorem c2746tll_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tll.values = true := by
  decide +kernel
theorem c2746tlr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tlr.values = true := by
  decide +kernel
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2746tll c2746tlr (by decide +kernel) c2746tll_closed c2746tlr_closed
theorem c2746trl_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trl.values = true := by
  decide +kernel
theorem c2746trr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746trr.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2746trl c2746trr (by decide +kernel) c2746trl_closed c2746trr_closed
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 21963517207
noncomputable def c2747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3ff7ffdf0f43fdcff4032
noncomputable def c2747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2747tll c2747tlr
noncomputable def c2747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc30f0c0c3c30ccc3cf38fce333bcce0f3bfce
noncomputable def c2747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3f0ffc303ffcff
noncomputable def c2747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2747trl c2747trr
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2747t⟩
theorem c2747tll_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tll.values = true := by
  decide +kernel
theorem c2747tlr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tlr.values = true := by
  decide +kernel
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2747tll c2747tlr (by decide +kernel) c2747tll_closed c2747tlr_closed
theorem c2747trl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747trl.values = true := by
  decide +kernel
theorem c2747trr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747trr.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2747trl c2747trr (by decide +kernel) c2747trl_closed c2747trr_closed
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 22027517207
noncomputable def c2748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c7c000000c0000c70f1
noncomputable def c2748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e3038c3200cb032003b3fd3ff7c3dc0f4c3d0ff7ffd
noncomputable def c2748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2748tll c2748tlr
noncomputable def c2748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc30f0f0c3ff380c3330c3cecf38cce033b0cef338fce
noncomputable def c2748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fc03f3f0ffc3c0fccff
noncomputable def c2748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2748trl c2748trr
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2748t⟩
theorem c2748tll_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tll.values = true := by
  decide +kernel
theorem c2748tlr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tlr.values = true := by
  decide +kernel
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2748tll c2748tlr (by decide +kernel) c2748tll_closed c2748tlr_closed
theorem c2748trl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748trl.values = true := by
  decide +kernel
theorem c2748trr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748trr.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2748trl c2748trr (by decide +kernel) c2748trl_closed c2748trr_closed
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 22539517207
noncomputable def c2749tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2749tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03bffd00c8c320ff73fdf0f4cfdf3f4ffd
noncomputable def c2749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2749tll c2749tlr
noncomputable def c2749trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cffce03cf0f30f3b3cec338ccef338fce
noncomputable def c2749trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfccff3ffcccff
noncomputable def c2749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2749trl c2749trr
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2749t⟩
theorem c2749tll_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tll.values = true := by
  decide +kernel
theorem c2749tlr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tlr.values = true := by
  decide +kernel
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2749tll c2749tlr (by decide +kernel) c2749tll_closed c2749tlr_closed
theorem c2749trl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749trl.values = true := by
  decide +kernel
theorem c2749trr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749trr.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2749trl c2749trr (by decide +kernel) c2749trl_closed c2749trr_closed
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 22603517207
noncomputable def c2750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c2750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef038c32003b00efff40320ff73fd3ff7032
noncomputable def c2750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2750tll c2750tlr
noncomputable def c2750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cffce03cf0f30f3b3cec338ccef338fce
noncomputable def c2750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfccff3ffcccff
noncomputable def c2750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2750trl c2750trr
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2750t⟩
theorem c2750tll_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tll.values = true := by
  decide +kernel
theorem c2750tlr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tlr.values = true := by
  decide +kernel
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2750tll c2750tlr (by decide +kernel) c2750tll_closed c2750tlr_closed
theorem c2750trl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750trl.values = true := by
  decide +kernel
theorem c2750trr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750trr.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2750trl c2750trr (by decide +kernel) c2750trl_closed c2750trr_closed
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 22667517207
noncomputable def c2751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3fc7ff100f70310fc7c000000c0000c73f1
noncomputable def c2751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00efff403230c83fdcff4cfd03f70fdf3f4ffd
noncomputable def c2751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2751tll c2751tlr
noncomputable def c2751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f303cf0f333cf3ce3f3bccec338cce0f3bfce
noncomputable def c2751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcc3f3fcfff3f0fccff
noncomputable def c2751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2751trl c2751trr
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751tll_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tll.values = true := by
  decide +kernel
theorem c2751tlr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tlr.values = true := by
  decide +kernel
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2751tll c2751tlr (by decide +kernel) c2751tll_closed c2751tlr_closed
theorem c2751trl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751trl.values = true := by
  decide +kernel
theorem c2751trr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751trr.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2751trl c2751trr (by decide +kernel) c2751trl_closed c2751trr_closed
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 22859517207
noncomputable def c2752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3ff7ffdf0f43fdcff4032
noncomputable def c2752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2752tll c2752tlr
noncomputable def c2752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3cf38fce333bcce0f3bfce
noncomputable def c2752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c2752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2752trl c2752trr
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2752t⟩
theorem c2752tll_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tll.values = true := by
  decide +kernel
theorem c2752tlr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tlr.values = true := by
  decide +kernel
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2752tll c2752tlr (by decide +kernel) c2752tll_closed c2752tlr_closed
theorem c2752trl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trl.values = true := by
  decide +kernel
theorem c2752trr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trr.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2752trl c2752trr (by decide +kernel) c2752trl_closed c2752trr_closed
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 22987517207
noncomputable def c2753tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff100c70310000c00f0003f1
noncomputable def c2753tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x338c32003b00e3ff7ffdf0f43fdcff4032
noncomputable def c2753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2753tll c2753tlr
noncomputable def c2753trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcc0f3c3cccf3cf38fce333bcce0f3bfce
noncomputable def c2753trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff3fcfff303ffcff
noncomputable def c2753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2753trl c2753trr
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2753t⟩
theorem c2753tll_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tll.values = true := by
  decide +kernel
theorem c2753tlr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tlr.values = true := by
  decide +kernel
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2753tll c2753tlr (by decide +kernel) c2753tll_closed c2753tlr_closed
theorem c2753trl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753trl.values = true := by
  decide +kernel
theorem c2753trr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753trr.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2753trl c2753trr (by decide +kernel) c2753trl_closed c2753trr_closed
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 21838717207
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc7f3f13c3c7f0f100fc7c0310c3c4f000000030000000c730f1
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc0fff000cc03ff00fff00e0c33b3032cc0f430323c03bf0ce
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 21902717207
noncomputable def c2755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70310003c0000c4cf1
noncomputable def c2755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff70fd30f7c3d03f43fd
noncomputable def c2755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2755tll c2755tlr
noncomputable def c2755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0ffce333bcce3f3b003
noncomputable def c2755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c2755trl c2755trr
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2755t⟩
theorem c2755tll_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tll.values = true := by
  decide +kernel
theorem c2755tlr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tlr.values = true := by
  decide +kernel
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2755tll c2755tlr (by decide +kernel) c2755tll_closed c2755tlr_closed
theorem c2755trl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755trl.values = true := by
  decide +kernel
theorem c2755trr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755trr.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c2755trl c2755trr (by decide +kernel) c2755trl_closed c2755trr_closed
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 21966717207
noncomputable def c2756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c7c000000c0000c70f1
noncomputable def c2756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef03800e00c8c32c03b3fd3ff7c3dc0f4c3d0ff7ffd
noncomputable def c2756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2756tll c2756tlr
noncomputable def c2756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0c3000f003c30f3ce3f3bccec338cce0f3bfce
noncomputable def c2756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fffc3cf0cfc300ff0ff
noncomputable def c2756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c2756trl c2756trr
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2756t⟩
theorem c2756tll_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tll.values = true := by
  decide +kernel
theorem c2756tlr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tlr.values = true := by
  decide +kernel
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2756tll c2756tlr (by decide +kernel) c2756tll_closed c2756tlr_closed
theorem c2756trl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756trl.values = true := by
  decide +kernel
theorem c2756trr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756trr.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c2756trl c2756trr (by decide +kernel) c2756trl_closed c2756trr_closed
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 22158717207
noncomputable def c2757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7cc0ff000310c00f000000c00f003f00
noncomputable def c2757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30cbf3d0ff4ffd30f7c3d3fc7ff100f4f3d
noncomputable def c2757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2757tll c2757tlr
noncomputable def c2757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c30f0f003cc0c0c3f338fcef03bf0e333bfce
noncomputable def c2757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffc0ff33f03ffcff
noncomputable def c2757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c2757trl c2757trr
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2757t⟩
theorem c2757tll_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tll.values = true := by
  decide +kernel
theorem c2757tlr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tlr.values = true := by
  decide +kernel
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2757tll c2757tlr (by decide +kernel) c2757tll_closed c2757tlr_closed
theorem c2757trl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757trl.values = true := by
  decide +kernel
theorem c2757trr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757trr.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c2757trl c2757trr (by decide +kernel) c2757trl_closed c2757trr_closed
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 22222717207
noncomputable def c2758tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1dae78dd5976b563756456678dd59005a616506b7400953d005093650456558dd590050023474000d2c5010009cb1405d3c000200000000080051c000200000002140597400953d
noncomputable def c2758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x65d0003c8ab74000f22add9e99eb6b755a67ad65d9e99eb401400070a76b00875e6b74296b6915900875e6b76986b690059e99d95976986b6965d0a5ada59755a67ad
noncomputable def c2758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 358246245) c2758tll c2758tlr
noncomputable def c2758trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xade000202c000234b1776b0027a5997699da8eadda676a3997800080b65d0956a385667a568676b9e95a185655a5686005a6740b8564009e4e76b5695a1ab74255a8e
noncomputable def c2758trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x656a678e9eb5a99e3a76560958e9c5427a619f75a9e9867eb582563a7150569867c56699e97776ba67a5dc5642569771500024cddd6800a55776b095a5ddd695a619f
noncomputable def c2758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 43633431) c2758trl c2758trr
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 337858606) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x9e9569a6709508d002000), (unpackWindows 6 2 6 0x76badd65d159005000), c2758t⟩
theorem c2758tll_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tll.values = true := by
  decide +kernel
theorem c2758tlr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tlr.values = true := by
  decide +kernel
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 358246245) c2758tll c2758tlr (by decide +kernel) c2758tll_closed c2758tlr_closed
theorem c2758trl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758trl.values = true := by
  decide +kernel
theorem c2758trr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758trr.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 43633431) c2758trl c2758trr (by decide +kernel) c2758trl_closed c2758trr_closed
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 337858606) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 22542717207
noncomputable def c2759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f1c0c4c310003c0000c4cf1
noncomputable def c2759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd30f7c3d33f43fd
noncomputable def c2759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2759tll c2759tlr
noncomputable def c2759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3c0cc3f3cfccfcef038ccef33bfce
noncomputable def c2759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc0fc0ffc3ffcff
noncomputable def c2759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2759trl c2759trr
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2759t⟩
theorem c2759tll_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tll.values = true := by
  decide +kernel
theorem c2759tlr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tlr.values = true := by
  decide +kernel
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2759tll c2759tlr (by decide +kernel) c2759tll_closed c2759tlr_closed
theorem c2759trl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759trl.values = true := by
  decide +kernel
theorem c2759trr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759trr.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2759trl c2759trr (by decide +kernel) c2759trl_closed c2759trr_closed
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 22606717207
noncomputable def c2760tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70310003c0000c4cf1
noncomputable def c2760tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bffd30cb3fd30f7c3d0ff4ffd
noncomputable def c2760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2760tll c2760tlr
noncomputable def c2760trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033f338fceff383f3
noncomputable def c2760trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c2760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c2760trl c2760trr
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2760t⟩
theorem c2760tll_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tll.values = true := by
  decide +kernel
theorem c2760tlr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tlr.values = true := by
  decide +kernel
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2760tll c2760tlr (by decide +kernel) c2760tll_closed c2760tlr_closed
theorem c2760trl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760trl.values = true := by
  decide +kernel
theorem c2760trr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760trr.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c2760trl c2760trr (by decide +kernel) c2760trl_closed c2760trr_closed
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 22798717207
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c8f00e0ccf403f10c0f43f3d0c3c4ffc0000c4f0c000000f0003cf003cf1
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fcc33ff3fccc03f33cffc0f3f33cc3cce3fc3830cef00cfc3f3
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 21781117227
noncomputable def c2762tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x16983e7862c82d2f9e18b2cb4be7862c02d2f9e18b16980a7862c85a029e18b12b4be7862c000029e1851698000030885a00000c212b48000100000000004000548000100b2d200004000003e78614
noncomputable def c2762tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x130b0a6f84c82d229be132cb48a6f84c02d229be13130b000284cb42c000a1312b48a6f84c02d2000a1316984df3b3c85a137cecf16980053b3c4c2cf9e18b2d0b3e7862c85a0014ecf20b4800284c
noncomputable def c2762tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295725524524) c2762tlll c2762tllr
noncomputable def c2762tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2281b41937ce9821664df3a605a5937ce982d060053a60001937ce9813064df3a600018014e98130b3e6f84cb42cf9be1320b4be6f84c02d2f9be1312b4be6f84cb2d2f9be1313060053a60
noncomputable def c2762tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb416f9be696165be6f9a55a56f9be6961658a6f9a50016f9be695305be6f9a54c1629be6940058a6f9a55a5629be69569580029a50000f9bca0400280029a58596000a696d058a6f9a5
noncomputable def c2762tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10941057) c2762tlrl c2762tlrr
noncomputable def c2762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095340185676) c2762tll c2762tlr
noncomputable def c2762trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2cb480065c14ad200197060b480065c1b42cf9d16c61683e745b14c2cf9d16c40b480065c1b2d2f9d16c52b4be745b182d2f9d16c40003e745b15a6029d16c61680a745b102d2f9d16c56983e745b1
noncomputable def c2762trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28053c3e5a56000126a165800049a85a0f9bd7661680a6f5d95a60f9bd764002800048ab42cf9bd706cb4be6f5c14c2cf9bd7052b4be6f5c1b42c00197040b4be6f5c182d2f9bd7056980a6f5d9
noncomputable def c2762trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1308622874049) c2762trll c2762trlr
noncomputable def c2762trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x53797b41737cd34a165cdf34d25a5737cd34ad0580534d2001737cd349305cdf34d20016014d34ad05cdf3c3e859737cf0f9695cdf3c3eb416014f0f8002cdf3c3e4c1737cf0f930580534d2
noncomputable def c2762trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c2d37cdebed0b4df37af5a6137cdebe0b4cdf37afb2d337cdebe1684df37af02d337cdebed0b00537af000137cdebecb480537af4ad2014debe0b480537af4c2c014debd2b4cdf37af
noncomputable def c2762trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48452941743) c2762trrl c2762trrr
noncomputable def c2762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307146796094) c2762trl c2762trr
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10962353) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f980537cde29bc0010000), (unpackWindows 15 3 5 0x1685930b42d05a610b2ed05a60b5a56002ecb4c1694ad205a40028000), c2762t⟩
theorem c2762tlll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlll.values = true := by
  decide +kernel
theorem c2762tllr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tllr.values = true := by
  decide +kernel
theorem c2762tll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295725524524) c2762tlll c2762tllr (by decide +kernel) c2762tlll_closed c2762tllr_closed
theorem c2762tlrl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlrl.values = true := by
  decide +kernel
theorem c2762tlrr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlrr.values = true := by
  decide +kernel
theorem c2762tlr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10941057) c2762tlrl c2762tlrr (by decide +kernel) c2762tlrl_closed c2762tlrr_closed
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095340185676) c2762tll c2762tlr (by decide +kernel) c2762tll_closed c2762tlr_closed
theorem c2762trll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trll.values = true := by
  decide +kernel
theorem c2762trlr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trlr.values = true := by
  decide +kernel
theorem c2762trl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1308622874049) c2762trll c2762trlr (by decide +kernel) c2762trll_closed c2762trlr_closed
theorem c2762trrl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trrl.values = true := by
  decide +kernel
theorem c2762trrr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trrr.values = true := by
  decide +kernel
theorem c2762trr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48452941743) c2762trrl c2762trrr (by decide +kernel) c2762trrl_closed c2762trrr_closed
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307146796094) c2762trl c2762trr (by decide +kernel) c2762trl_closed c2762trr_closed
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10962353) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 21781117247
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380ff30f4c32303803103c400c0003c000c303f1
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 21781117327
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce03fcc3230f4f3d3cc830c00c7f000003c00f3003f1
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 21781117347
noncomputable def c2765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce03fcc3230f4f3d3cc830c00c7f000003c00f3003f1
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2765t⟩
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  decide +kernel
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 21781117447
noncomputable def c2766tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xadf9d8ad7002424ab74adf858ad71facda1f54009858ad70026762b5c7eb95a7d5000256891426b95a7d5231c000200000000080051c00020000035024509acda1f54
noncomputable def c2766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x98655da6b7e19576926b96755849acd855617eb3615585fae59d56126b0028d26b8c008d1d00908d750400253c5010000021404000d2c5010050023475fac00a349
noncomputable def c2766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 186766371700) c2766tll c2766tlr
noncomputable def c2766trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x59e568fab542368867dd00248d801423502e25d00248d8016195a3e0050001c2802659e5adadf96796b4024d865adadf9e55da6b7c235da1adf36196b6b8c00070a
noncomputable def c2766trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x26b08d863dfac23618f26b9e59dfc9ae19677f7eb8659dfdfae79677f0008653c9eb56795a9e00008d2c5df5e59d8967d7361625895e59d896ad58656a78002794f27
noncomputable def c2766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 40212387990) c2766trl c2766trr
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 645486441) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x9679e586536108d002000), (unpackWindows 7 2 6 0x7eb26bae3adf009005000), c2766t⟩
theorem c2766tll_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tll.values = true := by
  decide +kernel
theorem c2766tlr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tlr.values = true := by
  decide +kernel
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 186766371700) c2766tll c2766tlr (by decide +kernel) c2766tll_closed c2766tlr_closed
theorem c2766trl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766trl.values = true := by
  decide +kernel
theorem c2766trr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766trr.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 40212387990) c2766trl c2766trr (by decide +kernel) c2766trl_closed c2766trr_closed
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 645486441) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 21781117467
noncomputable def c2767tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x36a000a332a9a8a6b8ccaa6ab9d93100daae764c4aa6a000a3300002e76694aa6a29d9312b138000100000000004000538000100000029d9a500da8a764c4
noncomputable def c2767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b548a6b9d5001a29ae755358800299d6d62000a6753548a6b9d50000b9aca040000a6f281aa6ab9ae3300daae6b8cc00000008a04002800299d
noncomputable def c2767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58664073420) c2767tll c2767tlr
noncomputable def c2767trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b58cd73b2e000a014ecf9b588053b2e000b35cecb9358cd73b2e4d620000e29b58800038a6d52b9ae754006ae6b9d5000a0000e293588053b2e
noncomputable def c2767trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a9a80535c7036a014d71ea9acd735a7036b35cd69c0004d735b76d5335ceb68006cd73ada6d52014eb680068053ada4d5335ceb680000053797
noncomputable def c2767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328353196762) c2767trl c2767trr
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328401529301) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b980535cd629ac0010000), (unpackWindows 9 3 5 0x1b5aa6adac5358800d6d529aa40028000), c2767t⟩
theorem c2767tll_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tll.values = true := by
  decide +kernel
theorem c2767tlr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tlr.values = true := by
  decide +kernel
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58664073420) c2767tll c2767tlr (by decide +kernel) c2767tll_closed c2767tlr_closed
theorem c2767trl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trl.values = true := by
  decide +kernel
theorem c2767trr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trr.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328353196762) c2767trl c2767trr (by decide +kernel) c2767trl_closed c2767trr_closed
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328401529301) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 21781117527
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc0ff3f3cf0f033c33f3cc00f03f000003c000303fc0
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03fcff23cc8cf23338c3d3cf4331fff00310fc4c32
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 21781117547
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c433c00c7cc00003c00fc0003c
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e3338f3230f4f3d30c8c0e
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 21781117567
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3130f033c3cf3f000003c000c03cc0
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce3338f3230f4f3d30c80f2
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 21976317207
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccce030c00e30c8f320c3833d0fc4c3df300000f003f0000c4f3d
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 22168317207
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380c330c833d3cf4f320fc7cc000c43000003c00fc00c3d
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 22296317207
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccce030c3323cf4c323cc8c3d00c43f13300000f003f00f30033d
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 22171517207
noncomputable def c2774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1fc03cc000c43000000c00f000f00
noncomputable def c2774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c38cce030cc3230f4f3d00c8f32
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tl.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tr.values = true := by
  decide +kernel
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 21790717207
noncomputable def c2775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f10fc7cc00003c00fc00031
noncomputable def c2775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfcf0e30c8f323038cce
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2775t⟩
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  decide +kernel
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 21797117227
noncomputable def c2776tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ddd16ce8d1d474db3a34751d16ce8d0b770051a345ddc01468d0b7745b3a345ddc0000c21d4700003082ddc0000c228b48000100000000004000548000100bad20000401d470051a34
noncomputable def c2776tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28ea366d74cbba8d9b5d328bb8a2d74c016e28b5d31cbb8a2d74cbaee28b5d31cbb8002744a3a828b5d32eea00027445ddd36ce8d28ea0002744016e0009d12eea0a2d74c
noncomputable def c2776tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787939539508) c2776tlll c2776tllr
noncomputable def c2776tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16e00196e5cbb80065b9a3a800196e4b7580028a55dd6000a296eea00065b9000a000a2940000a2d2810000d9b4a06ebbb66d74c72eed9b5d328bbb66d74c00000008a05d4580028a5
noncomputable def c2776tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb77366d5d15ddcd9b57457770a2d5d1751c28b5744b770a2d5d1751cd9b5745cbbb66d5b9a2eed9b56e6eea366d5b9baee00196e68ea366d5b9016ed9b56e6ebbb66d5b9
noncomputable def c2776tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2799110743481) c2776tlrl c2776tlrr
noncomputable def c2776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24618915660) c2776tll c2776tlr
noncomputable def c2776trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x75160001268b75800049a5dd6d9b6775d45b66d9dd2dd6d9b6774002800048aa396d9b67757758a2d9dd000ad9b6775d458a2d9dda39628b6776ee58a2d9dd2dd628b6776ee5b66d9dd
noncomputable def c2776trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ee5cdb3bb6751736ceed8002cdb3bb62dd716ceed9775c5b3bb6a39736ceeda8e5c5b3bb6bb9716ceedaee58051bb6000a0146eda8e58051bb6000b16ceed9d45c5b3bb6
noncomputable def c2776trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612089132186) c2776trll c2776trlr
noncomputable def c2776trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ddd16cdabe8ea45b36af751d16cdabe8bb80516afbaee0145abcb7745b36af016e0145abe8ea00516afbba80145abc00045b36975dd736ceed80000051697000136cda5dcbb80516af
noncomputable def c2776trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28bbcdb36afbaef36cdabc05bcdb36afa3a936cdabeeea4db36af72ef36cdabdd474db36af2ddd36cdabe8bbc5b36af016f16cdabdcbbc5b36afbaef16cdabd7774db36af
noncomputable def c2776trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3223982913199) c2776trrl c2776trrr
noncomputable def c2776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787536886710) c2776trl c2776trr
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 681761245) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x136ce2d980516cda28b40010000), (unpackWindows 16 3 5 0xbaef45ddcbb80b7bba9475177716ee751cbbacb75ba8bbb97472c0028000), c2776t⟩
theorem c2776tlll_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tlll.values = true := by
  decide +kernel
theorem c2776tllr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tllr.values = true := by
  decide +kernel
theorem c2776tll_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787939539508) c2776tlll c2776tllr (by decide +kernel) c2776tlll_closed c2776tllr_closed
theorem c2776tlrl_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tlrl.values = true := by
  decide +kernel
theorem c2776tlrr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tlrr.values = true := by
  decide +kernel
theorem c2776tlr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2799110743481) c2776tlrl c2776tlrr (by decide +kernel) c2776tlrl_closed c2776tlrr_closed
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24618915660) c2776tll c2776tlr (by decide +kernel) c2776tll_closed c2776tlr_closed
theorem c2776trll_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trll.values = true := by
  decide +kernel
theorem c2776trlr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trlr.values = true := by
  decide +kernel
theorem c2776trl_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612089132186) c2776trll c2776trlr (by decide +kernel) c2776trll_closed c2776trlr_closed
theorem c2776trrl_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trrl.values = true := by
  decide +kernel
theorem c2776trrr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trrr.values = true := by
  decide +kernel
theorem c2776trr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3223982913199) c2776trrl c2776trrr (by decide +kernel) c2776trrl_closed c2776trrr_closed
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787536886710) c2776trl c2776trr (by decide +kernel) c2776trl_closed c2776trr_closed
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 681761245) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 21797117247
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc7c03100fc7f00c00000f0003c0300031
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fff0fe003ff30320c0f7303d0c0c830fe
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 21797117327
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe03fc3f130f4c323033c0c0003c000030031
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 21797117347
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233f80310003c00f0303f1
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 21797117367
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3230f8cfe00c43f10003c00f030c3d
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 21797117467
noncomputable def c2781tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a066d989e96c4016698a5b126d9a6296c401660009af26d980026bc0000000040005380001009b4e000040005989e96c4
noncomputable def c2781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6cda98a6335b3689e98cd000a98a6334b36a6298cd6cda0009e7400289e98cd000098aca04002800279d2cda0009e74b3689e98cd
noncomputable def c2781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10400385) c2781tll c2781tlr
noncomputable def c2781trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaf4c66b8b36c5319a66cdb14c6698002804f9ae6cda013e698b36bd319a62cda0000e29b36800038a2cda013e699b36bd319a6
noncomputable def c2781trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26d9c5314b70166f4c52de6d9bd314b7016714c52dc059804f4b70000013d65c0003d31597000114c565e6d9804f4b7
noncomputable def c2781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 743643566) c2781trl c2781trr
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089546) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x114c5e98804f4c5227a40010000), (unpackWindows 6 3 5 0x26d980b36cda59b40028000), c2781t⟩
theorem c2781tll_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tll.values = true := by
  decide +kernel
theorem c2781tlr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tlr.values = true := by
  decide +kernel
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10400385) c2781tll c2781tlr (by decide +kernel) c2781tll_closed c2781tlr_closed
theorem c2781trl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trl.values = true := by
  decide +kernel
theorem c2781trr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trr.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 743643566) c2781trl c2781trr (by decide +kernel) c2781trl_closed c2781trr_closed
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089546) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 21797117527
noncomputable def c2782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fc8cfe3ff8c320cc43f130f4cf2
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2782t⟩
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  decide +kernel
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 21797117547
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff80ff30c8cfd3ff4cfe0fc7ffc00c7c3c0003c00f3f0c3d
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 21797117567
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233f80310003c00f0f03f1
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 21928317207
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d03f43f10003c0000c4c3d
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fcffefff4c3233f83c3
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 21992317207
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd0fc4c3d0003c0000c7c3d
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0ff8ffe30c80fe33f83c3
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 22056317207
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff7c3df3f43f10003c0000c4c3d
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c330c8cfe3ff80ff
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 22184317207
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d3cf40310fc4c3dfc03cc00003c000c03fc0
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe0f0c0ff30c8f32f3f43fdfff4cfe
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 22312317207
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d00c43f1f0f7cc03f03f000003c003303fc0
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c33ff80c303fc3323ccbffdf3f43fd30c8cfe
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 22376317207
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf7cfd30f7c3d3cf7fc000c7f000003c00f3003f1
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3030f0c0ff33f8ffefff4c323cc8003
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 22568317207
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f43f10003c0000c4c3d
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffefff4c3233f83f3
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 22632317207
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe30c8cfe0fcc3fdf0f7cfd0fc4000f00003130f7ffd
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 22696317207
noncomputable def c2793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe30c8cfe0fcc3fdf0f7cfd0fc4000f00003130f7ffd
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2793t⟩
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  decide +kernel
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 22888317207
noncomputable def c2794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe30c8cfe0fcc3fdf0f7cfd0fc4000f00003130f7ffd
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2794t⟩
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  decide +kernel
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 23016317207
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe30c8cfe0fcc3fdf0f7cfd0fc4000f00003130f7ffd
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 21803517207
noncomputable def c2796tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa26c5f34002800269d2cd60009a75735800269d00000008a0400009a92810000000040005380001009ace000040000045e9281
noncomputable def c2796tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaf8be699735800038a000a0136698002b62f9a65cd717c5f34002800038a5cd626c5f34002c5f17cd2cd717c5f34b35800038a
noncomputable def c2796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770285705165) c2796tll c2796tlr
noncomputable def c2796trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2cd6f8be719735804d9c62cd6d8be719735b62f9c6016717c56fa6b9c5f15be9ae600096d805989b15be9ae626c56f8b35804d9c6
noncomputable def c2796trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b9be2f8af0166d8be2be6b9b62f8af0166f8be2bc059804d8af0000013525c000362f4970000f8bd25e6b9804d8af
noncomputable def c2796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594974468550) c2796trl c2796trr
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24024982966) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c44d8be2f6c5e01340010000), (unpackWindows 6 3 5 0x26b980b35cd659ac0028000), c2796t⟩
theorem c2796tll_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tll.values = true := by
  decide +kernel
theorem c2796tlr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tlr.values = true := by
  decide +kernel
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770285705165) c2796tll c2796tlr (by decide +kernel) c2796tll_closed c2796tlr_closed
theorem c2796trl_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796trl.values = true := by
  decide +kernel
theorem c2796trr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796trr.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594974468550) c2796trl c2796trr (by decide +kernel) c2796trl_closed c2796trr_closed
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24024982966) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 21806717207
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fccfe3ff80ff3ff4c3d33f40310003c000fc4c32
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 21813117227
noncomputable def c2798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe03fc3f130f4c3203303cc0003c000030031
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2798t⟩
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  decide +kernel
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 21813117267
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3100fc4fccc00f3000313f30003c000000f0003c300f0cc
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc30fe033f83cfef00fbc33e0ccf430320cfc800fe
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 21813117287
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233f80310003c000f303f1
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 21813117327
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccfe3ff8c3230f4f3d3cc8031ff003ccfc00000f000300f3003f1
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 21813117347
noncomputable def c2802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcc00c7f0cf3303ccf303fc00003c00fc03c0c
noncomputable def c2802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff233f8ffe30c8f320fc4c3d3cf4cf2
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2802t⟩
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  decide +kernel
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 21813117447
noncomputable def c2803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe3ff4c323ff83f130f43fc0003c0000c4cfd
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2803t⟩
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  decide +kernel
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 21813117467
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3233f80310003c000ff03f1
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 21813117527
noncomputable def c2805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c0003c000f00cfc
noncomputable def c2805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fc8cfe3ff8c320cc43f130f4cf2
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  decide +kernel
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 21813117547
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3233f8ffe00c43f10003c000ff0c3d
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 21813117567
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0ff8ffe33c83f20fc4c3d30c8ff2
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 22200317207
noncomputable def c2808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7fc000c7f000003c000c03cc0
noncomputable def c2808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffe0f0cf323cf43fd30c8cfe
noncomputable def c2808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2808tl c2808tr
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2808t⟩
theorem c2808tl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tl.values = true := by
  decide +kernel
theorem c2808tr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tr.values = true := by
  decide +kernel
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2808tl c2808tr (by decide +kernel) c2808tl_closed c2808tr_closed
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 21819517227
noncomputable def c2809tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033300cc30333000c00000f0000003000cc
noncomputable def c2809tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30f3ccfcf3033ccc0f30c3ccf0f3333cc
noncomputable def c2809tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c2809tlll c2809tllr
noncomputable def c2809tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc733f13cfc7c3f1c0fc4c3f10cfc70031fff300031cff30cfccf3f303fcc3ff3003f1
noncomputable def c2809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200652) c2809tll c2809tlr
noncomputable def c2809trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcbcff20ffcb0ff2cc0f4303203fc8cff2
noncomputable def c2809trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff803fec0ff8f0fefffc830fecc3fbf0fe
noncomputable def c2809trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2809trll c2809trlr
noncomputable def c2809trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ff00ff303fffffecfff8fffe003ffcffec3ff8cffefcff833feccff8f3fe03ff83ffe
noncomputable def c2809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c2809trl c2809trr
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2809t⟩
theorem c2809tlll_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tlll.values = true := by
  decide +kernel
theorem c2809tllr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tllr.values = true := by
  decide +kernel
theorem c2809tll_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c2809tlll c2809tllr (by decide +kernel) c2809tlll_closed c2809tllr_closed
theorem c2809tlr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tlr.values = true := by
  decide +kernel
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200652) c2809tll c2809tlr (by decide +kernel) c2809tll_closed c2809tlr_closed
theorem c2809trll_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trll.values = true := by
  decide +kernel
theorem c2809trlr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trlr.values = true := by
  decide +kernel
theorem c2809trl_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2809trll c2809trlr (by decide +kernel) c2809trll_closed c2809trlr_closed
theorem c2809trr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809trr.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c2809trl c2809trr (by decide +kernel) c2809trl_closed c2809trr_closed
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 21819517287
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83f13fc4c3d3f300310003c003330cf1
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03f03ff0ff0ff8ffef0f8cfef3fbffe
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 21819517327
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310c30ccc3f33cc00003c00fc03fc0
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f83fe3ff8f3230f4f3d30c83f2
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 21819517367
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310fc4f0c3330fccf303fc00003c00fc00c0c
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03fc33e33f83fe03c83f23cf4c323cc803e
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 21819517387
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4fcc00c40f1f303fc00003c00fc00ccc
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f03fccfe0ff8ffe30f8f3e30c8f320fc80fe
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 21819517427
noncomputable def c2814tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdd7af6bead3b5ebdafab4dd7a86bead3b5ea1afab43ef6f6bead375e8008ab4ed7a0022ad37ba8000408000000004000558000100af6a0001080fbda1afab4
noncomputable def c2814tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf6e4a040028002bad01f6015f7f0000000228100002bcca040038affdc43ef6000ab72bdab5edebcaf6a0437af37bab5edebc000ef6ff71007db5eddfc
noncomputable def c2814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3829635538620) c2814tll c2814tlr
noncomputable def c2814trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdfc4e080005ff1382ed7af6bdb54003a1af6ed000ef6bdbb7b5ea1af6d53ef6f6bdb54fbda1af6d5dd7a0021b57b5e80086d5dd7a86bdb5775ebdaf6d5
noncomputable def c2814trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdeead7b5fdebdab5ed7f701f6d7b5fbf7ba810d7f7af6a0435fdc00000579970000d7b727c0028057fce0000f6fe2580000aff896000ad7b7f9807d810d7ef
noncomputable def c2814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c2814trl c2814trr
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1081660704469) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x57fbdbf00aef6bd0d7b5ed021a00200010000), (unpackWindows 9 3 5 0x76bddd7a7dec07dd7b5deea001c0028000), c2814t⟩
theorem c2814tll_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tll.values = true := by
  decide +kernel
theorem c2814tlr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tlr.values = true := by
  decide +kernel
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3829635538620) c2814tll c2814tlr (by decide +kernel) c2814tll_closed c2814tlr_closed
theorem c2814trl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814trl.values = true := by
  decide +kernel
theorem c2814trr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814trr.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c2814trl c2814trr (by decide +kernel) c2814trl_closed c2814trr_closed
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1081660704469) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 21819517467
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcffefffbcfef0f8cfe0ff8c320fc4c3d3ff0000f000cfc00c43f2
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 21819517487
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4c3d33f4ffc0003c0033f0031
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff03ffcff0ffcffe0fc8cfe0ffbc3f
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 21819517527
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfe0ff8ffe33c83f20fc4c3d30c8ff2
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 21819517567
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe03fccfe30c83f20ff80310fc4cfc0003c003ff0c3d
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
