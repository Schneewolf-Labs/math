import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part078
noncomputable def c656M : Machine 4 := unpackMachine4 11944639207
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdffc7c3dfcf7f310000031f0c7cf1
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf000c30f333ccfe03c8c3e3cf8ffe
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 12584639207
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c433100000c000c7f31
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0330c3cccf3cf8cfefff40f230f8ffe
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 14120639327
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe33ffc3d03c8c3ef030031000000c3033c31
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 14120639427
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33f80f230fbcfe30f4031f0c4c3c0003c00f0f3c3d
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 14120639527
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331fcc40313ff3ffcf0c4cfcf3f3c3c00003c0fcf03fc
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3cf8cfe3ffbffd03cbf3dffc7c3df3f4c3e
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 18664639207
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff3fbc33f0fcc3ef0f40f2f0c4000f00003130f4cfe
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 20520639227
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe33ffc3d03c8c3e0f30031000000c0333c31
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 20520639267
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf4cfdf0f7ff130f4f3dfcc7c310cc43cc00003c000c7cf1
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0ff8ffe33fcf3e03f80f23ff7ffd30f8cfe
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 20520639287
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dfcf7f31f3c7ff100c7c3100003c00f30331
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff3cf8cfefff40f230f8ffe
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 20520639327
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfcc7cf1ffc403100003000f33c31
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33f8ffe33fcc3ef3f7ffd03c8f3e
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 20520639347
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfcc7cf1ffc7c3100003cc00c4331
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33f8ffe33fcc3ef3f7ffd03c8f3e
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 20520639367
noncomputable def c667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4fcc00003c00f33fcc
noncomputable def c667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7c3df3c4ff1ffc7f3d
noncomputable def c667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c667tll c667tlr
noncomputable def c667trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0cf8f3efcf8c3e03c8cf23fcbc3e
noncomputable def c667trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0ff8ffefffbcff
noncomputable def c667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c667trl c667trr
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667tll_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tll.values = true := by
  decide +kernel
theorem c667tlr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tlr.values = true := by
  decide +kernel
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c667tll c667tlr (by decide +kernel) c667tll_closed c667tlr_closed
theorem c667trl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667trl.values = true := by
  decide +kernel
theorem c667trr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667trr.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c667trl c667trr (by decide +kernel) c667trl_closed c667trr_closed
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 20520639427
noncomputable def c668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcff03c3cfcf3cc00003c00fc003c0
noncomputable def c668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc40310ff0ffcfff3c31
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c668tll c668tlr
noncomputable def c668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3efff40f230fbf3d30f7c3d3cf7cfd
noncomputable def c668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0fff3f8ffefff8cff
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tll.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tlr.values = true := by
  decide +kernel
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trl.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668trr.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 20520639447
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dfcf7f31f3c7ff100c7c3100003c00ff0331
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffccfe3ff8cff03c8c3ef3f4ffdfff4f3e
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 20520639467
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c8c3e33fbc3100003fc00c7c3d
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 20520639487
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c8c3e33fbc3100003fc00c7c3d
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 20520639527
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7f31f3c7ff100c7c3100003c00ff0331
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33f8ffe33fcc3ef3f7ffd03c8f3e
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 20520639547
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3ff8cff30f80f20fc8cfef3f43f1f0f403100003fcf0c7ffd
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 20520639567
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff33f83f230f8ffefff7c3df3f403100003fcf0c40f2
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 22184639207
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ff1f0f7f3df0c7f31000030000c7cf1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff83c333fcf3efff40f230f8cfe
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 22824639207
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c433100003c000c7f31
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcffe0fcccff30f8f3e0ff7ffd03c8cfe
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 24744639207
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ff1f0f7f3df0c7f31000030000c7cf1
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0f0ccff0ffccfe03c8c3e3cf8ffe
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 25384639207
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c433100003c000c7f31
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff3cf8cfefff40f230f8ffe
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 7790887327
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303ccfe30f80fef3fbc3100c4c313030000c00000cf0300f2
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 7790887387
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c4c31f0c4c0c00030000033c0c
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c00303f8cfef3fbc03
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 7790887587
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00f303c30f330000030000c030c0
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc4031ccf0f3cfcf0c31
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03fc0ccfe30f8f3e03fbcfe
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0ff30cc0ff03ff0f
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 9071023207
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd0c0f4333d003f4f03100003c000000c403f1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f33cf00f3c33c33fe03fc8303e0c3f8f003
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 20590887327
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4f03100c3030cc0f333c300f03000c0000003c000f3003ccc0
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0fcf33f3f00cf3033c0fc30fe0f3f8303e3ccc400f20f0f8f003
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 20590887387
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc43313cc4c31f330031f0c40ccc03330c0300000c003300c300ccc
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fff03f30fc3ff00fcfe300c0fe30f8f3e33f8303
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 20590887587
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f303cccf00fcc3003c00003000cc033c0
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4c31f0c43313ff3ffcf3f03fccff0031
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc03fc0ccc303f8cfe03c8c3e3cfbcfe
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3fffc3f3f0ffc330fcf3f
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 21870919207
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4c31000300000c7c31
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23f37fcd03cbccdffc40cd33343cd
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ffffbc0300fc3fe03f8cfef3f8ffe
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 21870943207
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc4030d3c0c40c313f0c7c0c0f3303cc0000003c000f0c000031
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0fcf33f3f00cf3033c0fc30fe0f3f8303e0f33400f20f0f8f003
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 2) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 21870959207
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccfcf03f00cfc3cfe0c0f830fe3c00c00f20c3343ccd3c0c40000f00000031033c403f2
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 21871023207
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7c310fc4031000300030c40fd
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc0330ffc3f33fbcfe0fc8c3e03f8ffe
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 21871031207
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc8ffdf3f43fdfff7c3103f4031000300030c4cfd
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fcffefffbcfe03f8cfe0ffbc03
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 21871039207
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc833fd0fff400f23c0c40ff100003c000000c430fd
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc03ff3cffc0fff3c00cf03f0c3f833fe0fff8f0ff
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 24430887327
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff31003c80c31000c4f0313f0c7cf00f0f03cc0000003c00003c0003cc
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cff00ffcff3f3c0fcfc3f0c3fcfc033fc0c3cfe0f0f830fe3c00c0fc3
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 11950887227
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03f8003f00cc3103c8c0c000300000c4c3e
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 24750887227
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc4c0c3c30031cc030c000030000c033c0
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3c3ff0cc3ff00ff0330f8f3e03fbcc3
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 430895287
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ec00c0310000c00303000d
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 430903287
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ec00c0310000c00303000d
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 430911287
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037031003700d3033c0c0000c00f000031
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00fcf230fbc3e03cb0f2c0c8c32f0c8cf2
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 430919287
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e000f00300c400d0000c0030300f2
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 430935287
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ec00c0310000c00303000d
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 430943287
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ec00c0310000c00303000d
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 430951287
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340310034c0d0030c0c0000c00f003c0c
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c003c00cc0300f8c3e30cbc3203cbc3e
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 430959287
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc3e000f00300c400d0000c0030300f2
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 430975287
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ec00c0310000c00303003d
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 430991287
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fb003f0cbc3d30c80f200f7c0c00c7c000000c003030c3d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 430999287
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0330f8003c00c03100f400c0000c0030300f2
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 431015287
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c300310cc40c00000c003c00c0c
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03c30fc0330f8f3ec00f303
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 431031287
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3ec00c0310000c00303003d
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 431039287
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23c3003100f4f000000c000c00c0c
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c30f3033cfb003f00ff03
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 430887327
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e30300000030031
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 430895347
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c4000303000d
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 430903347
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c4000303000d
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 430911347
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d00c70310000c0cf03000d
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3c8c3ef0fb0f230cbc3203c8cf2
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 430919347
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e000c00d0000c0c00c40f2
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 430935347
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c4000303000d
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 430943347
noncomputable def c715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c4000303000d
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  decide +kernel
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 430951347
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3037c0c000000c3030031
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03e30cbc3203c8c3e
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 430959347
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e000c00d0000c0c00c40f2
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 430975347
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230f80310000c00303003d
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 430991347
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc0330cbc3203c803d30f7c0c0000c0c00c7c3d
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 430999347
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3e300c031000000c303003d
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 431015347
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30cf3e03c8c3ef00c0310cc4c0c00000c03c3003d
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 431031347
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c4000303003d
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 431039347
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f30fc0330f8f3efc0c03100f4c0c00003003c300f2
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 1710887387
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0300c400030300f2
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 2990887387
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0300c400030300f2
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 4270887387
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb03230cbc3200c70310000c0cf030032
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303fc3e33cbcf230fbc03
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 5550887387
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c0f20000c0c00c4c3e
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 8110887387
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0300c400030300f2
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 9390887387
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0300c400030300f2
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 10670887387
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c8c32f0cbc0c000000c3030031
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0330fbc3e000fc03
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 11950887387
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003f00c0f20000c0c00c4c3e
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 15790887387
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff3f80fe33fbc0303c8c31f0c7c0c0000c0c00c4c3e
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 17070887387
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc0300fcc32f0cbc0c0000c0c00c40f2
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 18350887387
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc003300fc0300c40f2000000c3030c3e
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 20910887387
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300ffc0330f8f3efc0c0310cc4c0c00000c03c300f2
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 23470887387
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30fbc0300c400030300f2
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 24750887387
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300fff033cfbc03030c03103c8c0c00003003c30c3e
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 430919427
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00fc0303c8c3e000c0310037c000000c0030f0c0d
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 430935427
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00c00d30340f200f0c3c0000c00f000031
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 430943427
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330340f230f80310003c0030f000d
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 431015427
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f40f230f80fc0003c0030f0031
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 11950887447
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000fc03003c0f230f80310000c3cf0c4cfe
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 24750887447
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e33f80f2f3c7ff130f8031f0c4c3c00003003cf3f31
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffffc3f0ffcc3f00ff030f0ff3f
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 430887527
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cc3e3cfbf030cc40fc00c4c3c00003c03cf00f2
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 430903547
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230f800d0000c3c00c40cd
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 430935547
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00c0310334c3c00003003cf00f2
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 430943547
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00c3310334f3c0000c3c00c40f2
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 430959547
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc33cfbc030c0c0cd03c8f3c0000c3c00c4c3e
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 430975547
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400030f00fd
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 430991547
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400030f00fd
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 431015547
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cc3e3cfbf0303f40310cc4c3c00003c03cf00f2
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 431039547
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ffc3fc0cf3ef00fcc303c803103f4c3c00003003cf0c3e
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 11950887567
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003f00c00f03c8c3e0000c3c00c40fe
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 24750887567
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf80f230f8f3c000030030f0031
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 1710887587
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf030fcc3f00cc3e3cfbf0300c433c3cf003c000030030f00f2
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 4270887587
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f803103c803e30f033c000030000f0f3c
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030ccc3f30cf033cf8c03f00ff03
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 5550887587
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000fc03003c0f20000c3c00c4c3e
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 8110887587
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf3cfbc03fc0c03103c8c3c00003003cf0c3e
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 9390887587
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf3cfbc03fc0c33103c8f3c0000c3c00c4c3e
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 10670887587
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8c3e00c433203c833c3cf0c3c0000300f0f3f3c
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30c0cff00ff030cf8f3efcf80c3
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 11950887587
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cff00c303fc0c0f230f8f3c0000c3c00c4f3e
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 14510887587
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f00f2
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 17070887587
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f00f2
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 18350887587
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0f20000c3c00c4c3e
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 20910887587
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fffc0cf3ef00fcc303c80310cc4c3c00003c03cf0c3e
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 23470887587
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfef00fc3f03c83f20000c3c00c4c3e
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 24750887587
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fff30fc03fc0c3c330f803103c8c3c00003003cf0f3e
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 494935227
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c40000030c0d
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 494935247
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c40000030c0d
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 494935267
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0313037c0d3033c0c000000cc030031
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3c8c3ef0fb0f230cbc3203c8cf2
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 494935287
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e000cc0d000000c00c40f2
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 494935327
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c40000030c0d
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 494935347
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c40000030c0d
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 494935367
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3037c0c000000c3030031
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc3e300c03e30cbc3203c8c3e
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 494935387
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e000cc0d000000c00c40f2
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 494935427
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330340f230f80310000c0000f000d
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 494935467
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc0330cbc3203c80313034c3c000003cf0f3c0d
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 494935487
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303c8c3e300c00d000003c00c4c0d
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 494935527
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30cf3e03c8c3ef00c331303403c00000c000c4f0d
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 494935567
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400000f0c0d
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 494935587
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f30fc0330f8f3efc0cc0d3c34031000003c0cc40f2
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 494943207
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e003400000c4c0d
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 8174959207
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc03303400000c40f2
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 20974959207
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300ffc0330f8f3efc0cc0d3c3403100000c00cc40f2
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 495015227
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230f8031000000c0330c3d
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 495015247
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ff0330f8f3d03c8f3e30f433100f40cc00000c000c433d
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 495015267
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3d0cf4f3d00c433100000c0033003d
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc0330f833e3cfbc03
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 495015327
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00cc3d3cf40cc000030000c40f2
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 495015347
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00cc3d3cf403100000cc0cc40f2
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 495015367
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf7ccc00c40cc00000c03330331
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3ef00ff03f0f833e03c8cf230f8f3e
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 495015387
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc33cfbc030c0cf3d03c803100000cc30f4c3e
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 495015427
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f40f230f80fc0003c0030f0031
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 495015447
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400003f0c3d
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 495015467
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e00c400003f0c3d
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 495015527
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cc3e3cfbf033cf433130f40fc00003c000c40f2
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 495015587
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ffc3fc0cf3ef00fcc303c8c3d3cf403100000fc0cc4c3e
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 8175039207
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c0cf3cfbc03fc0cf3d03c8031000030030f4c3e
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 20975039207
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c0fffc0cf3ef00fcc303c8c3d3cf403100003c00cc4c3e
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 8302887227
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0300c400000300f2
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 8302887247
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0300c400000300f2
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 8302887267
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03100cb0323033c0c000000cc030031
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0fbc03303fcf203cb0f233c8c3e
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 8302887287
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c0f2000000c00c4c3e
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 8302887327
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0300c400000300f2
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 8302887347
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0300c400000300f2
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 8302887367
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230cbc0c000000c3030031
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0300f8c3ef0fbc03
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 8302887387
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003f00c0f2000000c00c4c3e
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 8302887447
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f80fef00cc31000003c00c40f2
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 8302887467
noncomputable def c808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c8c3ef00c03130c8c3c000003cf0f3c32
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  decide +kernel
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 8302887487
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003c0f2000003c00c4c3e
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 8302887527
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff033cfbc03f30c33103c803c00000c000c4c3e
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 8302887567
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc0300c400000f00f2
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 8302887587
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f030c303fc0fcc3000cc3e3cf8031000003c03cbc03
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 9582935207
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fbc03003400000c40f2
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 9583015207
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff033cfbc03f30c03d03c803100000c00cc4c3e
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 21102887227
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c031000000c03300f2
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 21102887267
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf803e30f833e00c433100000c003300f2
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfccc3f00cf03fc0fcc3
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 21102887287
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33ff30fc03fc0c03f30f833103c80cc00000c000c4f3e
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 21102887327
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c0f230f80cc000030000c4f3e
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 21102887347
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c0f230f803100000cc0cc4f3e
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 21102887367
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0cc80f233cbccc00c40cc00000c03330331
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ffc0ccc33cfbf3ef00fcc3
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 21102887387
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfff03f00c303f30cc3e3cf803100000cc03c8003
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 21102887467
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f00f2
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 21102887487
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f00f2
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 21102887527
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc330f833103c80fc00003c000c4f3e
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 21102887567
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e00c40f20fc83fc00000fc33f0ffc
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0ff8ffef00fc3f
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 21102887587
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fff0cc3ff30c303fc0c3c3000cc3e3cf803100000fc03cbc03
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 22382935207
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30c0f230f803100003000334f3e
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 22383015207
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc330f80fd03c803100003c00cc4f3e
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 750935247
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3330fbc3e33cbc0d03cbcf2c0c7c0c00c400c0003c003030c0d
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 750935267
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034031c0c4c0dc030c0c0003c000033c0c
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcf230fbc3e03cb0f2c0c8c32f0c8cf2
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 750935287
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0333c0cc00f230034f00d0c0f8300c000c73000000003000fc000000d
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 750935327
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0ccc0df0340f23033c0c0003c000030031
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 750935347
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc333037c0d03cbc0c00c400c0003c00303000d
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 750935367
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340313034c0c0003c000033c0c
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03e30cbc3203c8c3e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 750935427
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cfc0d0034c0d03c8c3cf0f3c000000c0000f0031
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 750935467
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cfc32f034c3203cbc3c00c403c0003c0030f0c0d
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 750935487
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f0340f230fbc3c00c403c0003c0030f0c0d
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 750935527
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcfcf0c3cf0f00fcff03cc00f03f000003c00030003c
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf33fc37c0d3c34331fff003130340f2
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 750935547
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4303c0f0f0003100c03f30000003f000ff003f0c0
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3330f0f8f0333f0cc00f23f034f30d00334303e
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 750943207
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0340f230f800d0003c0000c4c0d
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 22510959207
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3034fc0d00037f0c0000c4f00dfcc03fc000cc03f0000000030000f00030c0
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fc0333030ccfc333cccc3c3e000cc00f23cc3400cd0c0f8f033
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 2) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 751015227
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c330cccf33300c0003c0000300cc
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3c8c3ef0fb0f230f7c3d03c8cf2
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 751015267
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc330ccc0003c000333ccc
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330fbc3e30cc03ec3c8cf2f3cb03e
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 751015327
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300ccf03030c3c33cc000303000003c00fc00c0c
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf330f8f3ef0ccf3dfcf4c3df330031f0f40f2
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 751015347
noncomputable def c845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc00c7f0c0330ccc0303cc00003c00fc03c0c
noncomputable def c845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3ccc3e3cfbc333cf7f3d30f7c3d0cf40f2
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  decide +kernel
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 751015367
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc803130f7c3d0330ccc0003c00f033ccc
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33e33c8c3ef0f8f3e
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 751015427
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cfc3d00c4c3d03c80fc33f0c3c0003c00f0f3cfc
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 751015447
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0ccc3df0f40f233f3cfc0003c0003f0031
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 751015467
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f40f230fbcfc00c40fc0003c0033f0c3d
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 751015527
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc3ff0cfcfcf00fcf3f03c0ff03f000003c00f303c3c
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efcccf3dfcf4c3d00c4331f0f40f2
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 751015547
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf313c0f43ffcffff000310c3f3f0fc00003f00003f03f3fc
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc3f3e3c0ccf3f3003c80cf23cff40ffd3fff4303e
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 3311023207
noncomputable def c852tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1f3c43f13fc70310003c0000c4cf1
noncomputable def c852tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd30f7c3d03f4cfd
noncomputable def c852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c852tll c852tlr
noncomputable def c852trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3ef0fbcf2fff40f233c83f2
noncomputable def c852trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3ffbffef0ccccf
noncomputable def c852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c852trl c852trr
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c852t⟩
theorem c852tll_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tll.values = true := by
  decide +kernel
theorem c852tlr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tlr.values = true := by
  decide +kernel
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c852tll c852tlr (by decide +kernel) c852tll_closed c852tlr_closed
theorem c852trl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852trl.values = true := by
  decide +kernel
theorem c852trr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852trr.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c852trl c852trr (by decide +kernel) c852trl_closed c852trr_closed
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 4591023207
noncomputable def c853tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f4ff1ffc4c3dc0c43f10003c0000c73f1
noncomputable def c853tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb03230cbc32cff4ffd33f7cfd0ff7ffd
noncomputable def c853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c853tll c853tlr
noncomputable def c853trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f8c3ef0fb0fe3fcbff2f3c83f2cfcb03e
noncomputable def c853trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf30cfc33cff8ffefff8c0f
noncomputable def c853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c853trl c853trr
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c853t⟩
theorem c853tll_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tll.values = true := by
  decide +kernel
theorem c853tlr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tlr.values = true := by
  decide +kernel
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c853tll c853tlr (by decide +kernel) c853tll_closed c853tlr_closed
theorem c853trl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853trl.values = true := by
  decide +kernel
theorem c853trr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853trr.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c853trl c853trr (by decide +kernel) c853trl_closed c853trr_closed
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 5871023207
noncomputable def c854tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c7c000000c0000c70f1
noncomputable def c854tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c8ffd0ff73fdfff70fd33f7c3dc0f4c3d03f7cfd
noncomputable def c854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c854tll c854tlr
noncomputable def c854trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffefff83fe33fbcfecffbff230fb3f2f3c83f23fcbc3e
noncomputable def c854trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fc0f033c00fc0cfc33c03f0cf
noncomputable def c854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c854trl c854trr
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c854t⟩
theorem c854tll_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tll.values = true := by
  decide +kernel
theorem c854tlr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tlr.values = true := by
  decide +kernel
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c854tll c854tlr (by decide +kernel) c854tll_closed c854tlr_closed
theorem c854trl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854trl.values = true := by
  decide +kernel
theorem c854trr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854trr.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c854trl c854trr (by decide +kernel) c854trl_closed c854trr_closed
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 9711023207
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f4333d0fcf430fd00fc40ff100003f000000c4f03d
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf0cff83ffe003c80ff20c0f8f033
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 12271023207
noncomputable def c856tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff000031fc303fcc0fcf03fc00fcc03f0000000030000f003ff00
noncomputable def c856tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc80ff20f3f403fd003c8f33d3fcf4f03d03fc4003d3f0f430fd
noncomputable def c856tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c856tll c856tlr
noncomputable def c856trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c300f3f0ccf3333fccc3ffe000cc3cfe0f0f830fe0cff8f033
noncomputable def c856trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cff0f3c33cfccf0cc3cf30f0303c3c0f3f03c3f0f
noncomputable def c856tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c856trl c856trr
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c856t⟩
theorem c856tll_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tll.values = true := by
  decide +kernel
theorem c856tlr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tlr.values = true := by
  decide +kernel
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c856tll c856tlr (by decide +kernel) c856tll_closed c856tlr_closed
theorem c856trl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trl.values = true := by
  decide +kernel
theorem c856trr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856trr.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c856trl c856trr (by decide +kernel) c856trl_closed c856trr_closed
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 16111023207
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfdf0c43f10003c0000c4c3d
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffef0cfc3f30f8cfefff40f20fcbcfe
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 17391023207
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4c3df0f40310003c000fc40fd
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc33f0fccfef3f8c3e03c83f2f0f8ffe
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 18671023207
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcff30f8cfefff40f20fc8ffe
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 22511023207
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcff30f8cfefff40f20fc8ffe
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 23791023207
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfe03c83f230f8ffe
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 22511031207
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc8ffdf3f43fdfff7c3d03f40310003c0030f4cfd
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fcffefffbcfe03f8cfe0ffbc33
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 4591039207
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf2c0c4c3d0003c0000c7c3d
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc33c0f8c3ef0fbc33
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 16111039207
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ef0cc0ff30f7c3d0003c0000c40f2
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 17391039207
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d03c80310003c0030f4c3e
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 18671039207
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff0ccc3f03ffc3d03c80310003c0030f4c3e
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 23791039207
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c83f230f8c3d0003c0000c7c3d
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33ffc330ff8ffefffbc3f
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 8494887327
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f30f8cfef3f8031f0c4c0c000000cf0300f2
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 8494887387
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c31f0c7c0c000000c3030031
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03303f8cfef3fbc33
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 21294887327
noncomputable def c870tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313f330f3cc3ff303f0c000000c0c0cc30f0cc
noncomputable def c870tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cbf3f1fffc7f0f1ff0c7f331ffcc7fcf1
noncomputable def c870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c870tll c870tlr
noncomputable def c870trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccccf0333f0ccf3fe0f0f8f0fe3f3f8fffe
noncomputable def c870trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffffcfffcfffff3ffc0fffc3ffccfff0ff
noncomputable def c870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c870trl c870trr
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c870t⟩
theorem c870tll_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tll.values = true := by
  decide +kernel
theorem c870tlr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tlr.values = true := by
  decide +kernel
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c870tll c870tlr (by decide +kernel) c870tll_closed c870tlr_closed
theorem c870trl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trl.values = true := by
  decide +kernel
theorem c870trr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870trr.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c870trl c870trr (by decide +kernel) c870trl_closed c870trr_closed
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 21294887387
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc400f20c3c43cf10cfc40fcc000c40ccc00000f0cc00f33f031
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff0ccfc30ff0f3fc033303ccc0ffe3c3f803fe3c0cff03f
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 2) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 2) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 21294887567
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f8031f0c40f20ff0ffc0000cfcf3f3ffc
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc33f3f83fe3ffbc3f
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 1070887227
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfcf2c3c8cf230f8031c0c4ccc000300cf3300f2
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 1070895247
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfcf2c3c8cf230fb031c037ccc0000ccc00c40f2
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 1070935247
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c0340f230f80310000c00333000d
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 1070959247
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34331003700d3330fcc00000c00330031
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc333ccff333cf8033c3340f230f8c33
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 1071015247
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc703d3f00ccc00000c03300fcc
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3ccc3ec3f73fd03c8f3e
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 1071039247
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4331c0f733d0f30fcc00003c03330031
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f33cfbc33cff40f230fbf33
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 12590887287
noncomputable def c879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf833103c8c3e3330fcc00000c00330031
noncomputable def c879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f00f0c3f30ffccfcf330cfc333ccc00f
noncomputable def c879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c879tl c879tr
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879tl_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tl.values = true := by
  decide +kernel
theorem c879tr_closed : every (GhostNGram.checkLocal c879M c879S 1) c879tr.values = true := by
  decide +kernel
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c879tl c879tr (by decide +kernel) c879tl_closed c879tr_closed
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 25390887287
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ef0cc33103c8c3e0f30fcc00003c03330031
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff3fcfff333cfcf30fcf03f
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 1070887327
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc03103c8ccc000030c3f30c3e
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1070895347
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf80f230fbc330cc4fcc00c43c000000c0333030d
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1070911347
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c8c3e00c4000333030d
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1070919347
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf30fcff333cfbc3303cc0f20cc430d3f300000f00ccc00c4c3e
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 1070935347
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc30d03c8fcc0000ccc00c4c3e
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 1070943347
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc30d03c8fcc0000ccc00c4c3e
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 1070951347
noncomputable def c887tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22813cda04bf5d0f36a5efd743cdaf7bf5d0003bf55d6400000000400003800bd44000e9d57590f368009d74
noncomputable def c887tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf368000eae0000bd58e080005756382000e000a258079bdfab350001aaeac74079813ab3501e697eacd40000045382
noncomputable def c887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551133) c887tll c887tlr
noncomputable def c887trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79bf556ea000faaea768079800b6ea01e69d55ba8f36bdfaed6000efd5b338f36813aed63cda97ebb58003817a9da
noncomputable def c887trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b7af7bdfae6de812f7eb9b7a97bdfac07cbdfaadb01e2000162c07c813aadb01f297eab6e6de80097eb
noncomputable def c887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2671067006083) c887trl c887trr
noncomputable def c887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980774094) c887tl c887tr
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x355d3dfa4bf405e809d3f554eaaf7bd2f7812f001600240010000), (unpackWindows 4 3 5 0x1e679b40038000), c887t⟩
theorem c887tll_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tll.values = true := by
  decide +kernel
theorem c887tlr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tlr.values = true := by
  decide +kernel
theorem c887tl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551133) c887tll c887tlr (by decide +kernel) c887tll_closed c887tlr_closed
theorem c887trl_closed : every (GhostNGram.checkLocal c887M c887S 2) c887trl.values = true := by
  decide +kernel
theorem c887trr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887trr.values = true := by
  decide +kernel
theorem c887tr_closed : every (GhostNGram.checkLocal c887M c887S 2) c887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2671067006083) c887trl c887trr (by decide +kernel) c887trl_closed c887trr_closed
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 2) c887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980774094) c887tl c887tr (by decide +kernel) c887tl_closed c887tr_closed
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 1070959347
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf300ccc3e3cfbc330c340310cc4ccc00000c03f300f2
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 1070975347
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0f230f80310000cc0333033d
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 1070991347
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfcf203c8cf230f833d3cf7ccc0000ccc00c7f3d
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 1070999347
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff333cfbc3333cc0f20cc433d3f3000033303cc00c4c3e
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 1071015347
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330cf40310cc4ccc00000c03f300f2
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 1071031347
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc33d03c8fcc0000ccc00c4c3e
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part078
