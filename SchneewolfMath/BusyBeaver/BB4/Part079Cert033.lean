import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c2651M : Machine 4 := unpackMachine4 18946295427
noncomputable def c2651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03cbc3330340310037c0d33f0c3cf0f3c000000c0000f3cfc
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2651t⟩
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 1) c2651t.values = true := by
  decide +kernel
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 18946303427
noncomputable def c2652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3f3037c0d03cbcfc00c7c3c0003c0033f000d
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2652t⟩
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 1) c2652t.values = true := by
  decide +kernel
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 18946319427
noncomputable def c2653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc33f0340f2f0cc03133f3cfcf0f0000f000c3c03f0c0d
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2653t⟩
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 1) c2653t.values = true := by
  decide +kernel
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 18946375427
noncomputable def c2654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ffc3d00c4c3d03c80fc33f0c3c0003c00f0f3cfc
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2654t⟩
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 1) c2654t.values = true := by
  decide +kernel
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 18946383427
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7cfc00c7c3c0003c0033f03f1
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0fcbc333ff7ffd03c8c3f
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 1) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 18946399427
noncomputable def c2656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fc0f2f0cfc3f30f7cfc00c7c3c0003c0033f3c3d
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2656t⟩
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 1) c2656t.values = true := by
  decide +kernel
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 18946303447
noncomputable def c2657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff0340f2f0cc00d0000cfc00c4c0d
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2657t⟩
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 1) c2657t.values = true := by
  decide +kernel
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 18946383447
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd00c43f10000cfcf3f3c3d
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f03c83f2f0cfc3f
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 1) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 18946247527
noncomputable def c2659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff30cc4ffc00c4cfc00003c00ff00f2
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2659t⟩
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 1) c2659t.values = true := by
  decide +kernel
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 18946263547
noncomputable def c2660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f340f2f0cc00d0000cfc00c40cd
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2660t⟩
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 1) c2660t.values = true := by
  decide +kernel
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 18946279547
noncomputable def c2661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc3cd0000cfc00c40f2
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2661t⟩
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 1) c2661t.values = true := by
  decide +kernel
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 18946295547
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcc0310f34cfc00003003ff00f2
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 1) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 18946303547
noncomputable def c2663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcc3310f34ffc0000cfc00c40f2
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2663t⟩
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 1) c2663t.values = true := by
  decide +kernel
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 18946319547
noncomputable def c2664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccfc330ccfcf30f340310cc4cfc00000c03ff00f2
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2664t⟩
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  decide +kernel
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 18946335547
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc3300c400033f03fd
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 18946359547
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f03cbc33f0fc3fd3ff7cfc0000cfc00c7ffd
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 18946375547
noncomputable def c2667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff30ff40310cc4cfc00003c03ff00f2
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2667t⟩
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 1) c2667t.values = true := by
  decide +kernel
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 18946383547
noncomputable def c2668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff40310000cfcf3f03f1
noncomputable def c2668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fcbc3330fccff
noncomputable def c2668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2668tl c2668tr
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2668t⟩
theorem c2668tl_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tl.values = true := by
  decide +kernel
theorem c2668tr_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668tr.values = true := by
  decide +kernel
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2668tl c2668tr (by decide +kernel) c2668tl_closed c2668tr_closed
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 18946399547
noncomputable def c2669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ff3cfc33fccc3f30ff40310cc4cfc00003c03ff00f2
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2669t⟩
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 1) c2669t.values = true := by
  decide +kernel
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 18965447567
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcc03103c8cfc00003003ff03ce
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 18968647567
noncomputable def c2671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcc33103c8ffc0000cfc00c43ce
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2671t⟩
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 1) c2671t.values = true := by
  decide +kernel
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 18975047567
noncomputable def c2672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccfc330ccfcf303c80310cc4cfc00000c03ff03ce
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2672t⟩
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  decide +kernel
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 18997447567
noncomputable def c2673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff303c80310cc4cfc00003c03ff03fe
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2673t⟩
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  decide +kernel
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 19007047567
noncomputable def c2674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ff3cfc33fccc3f303c80310cc4cfc00003c03ff03fe
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2674t⟩
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 1) c2674t.values = true := by
  decide +kernel
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 18946247587
noncomputable def c2675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc0f2f0cfcfc0000cfc00c4c3f
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2675t⟩
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 1) c2675t.values = true := by
  decide +kernel
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 19010255227
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcf2c3c8cf2f0ccccdf334031000300cc0c40f2
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 19010255287
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8ccdf3340f2c0c40f1000300c00c70f1
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccffffc80330fcb3f23fcbc33
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 19010255327
noncomputable def c2678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33340f2f0cc0310000c00c03000d
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2678t⟩
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  decide +kernel
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 19010255387
noncomputable def c2679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0fcc330fc8033f0cfccd0334ccd00c4000003300c03c40f2
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2679t⟩
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  decide +kernel
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 19010255427
noncomputable def c2680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fccf203cb0f2f3c8ccd003700d00c4000300303cc0c7ccd
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2680t⟩
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  decide +kernel
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 19010255527
noncomputable def c2681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc733cc3f33fc0f00fc000000c0330303c
noncomputable def c2681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffcf3ffccc3f03cbc330c34ccd3f37f33
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2681t⟩
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  decide +kernel
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 19010255587
noncomputable def c2682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff37ccd0fc4ccd0f343fccff00fc000303cc3f0031
noncomputable def c2682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fc3f33fcccf30fcbc33f3cfff3
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2682t⟩
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  decide +kernel
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 19013471207
noncomputable def c2683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ff00e33cbcf2f0cfccd03cb031000003133370f2
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2683t⟩
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 1) c2683t.values = true := by
  decide +kernel
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 19029471207
noncomputable def c2684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ff00e03c800e30cc0cd33340310000c000034032
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2684t⟩
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 1) c2684t.values = true := by
  decide +kernel
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 19061471207
noncomputable def c2685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03cb03ef0cc30d0000cc000c4ccd
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2685t⟩
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 1) c2685t.values = true := by
  decide +kernel
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 19010295227
noncomputable def c2686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc0f2f0cfcf333340310cc43c000000c00c30fcd
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2686t⟩
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  decide +kernel
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 19010295247
noncomputable def c2687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13337f0c000030c3c30031
noncomputable def c2687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330fc8ff2ffc8c3f
noncomputable def c2687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2687tl c2687tr
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2687t⟩
theorem c2687tl_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tl.values = true := by
  decide +kernel
theorem c2687tr_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687tr.values = true := by
  decide +kernel
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 1) c2687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2687tl c2687tr (by decide +kernel) c2687tl_closed c2687tr_closed
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 19010295267
noncomputable def c2688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc3300c40000c30ccd
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2688t⟩
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  decide +kernel
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 19010295327
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffccfcd03c8031000030c3337c33
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 1) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 19010295347
noncomputable def c2690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffccfcd03c8031000030c3337c33
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2690t⟩
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 1) c2690t.values = true := by
  decide +kernel
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 19010295367
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccd3f3403100003000c300cd
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff3330cfc333ccfcf3
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 19010295387
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303c83f23f34ccdf337fcd03c7f0c00c430c00003003c300cd
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30ffff300fff33f0ccf33f3cfc3f
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 19010295427
noncomputable def c2693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc0f2f0cfcf333340310c34fc00000cc00cf0fcd
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2693t⟩
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  decide +kernel
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 19010295467
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcf203c8cf2f0cc0313334f3c000033cfcf3ccd
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 19010295487
noncomputable def c2695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330ffcf3fccccf33fcc0f20f34fcd00c40000c0033c3337c33
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2695t⟩
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  decide +kernel
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 19010295527
noncomputable def c2696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff33f34331333433c00000c000c40f2
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2696t⟩
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  decide +kernel
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 19010295547
noncomputable def c2697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd03cbccd0334ccd3f37f3c00c433c00003003cf00f1
noncomputable def c2697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcc3ff0ffcf3f0cff33ffccf3f
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2697t⟩
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  decide +kernel
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 19010295567
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffccfcd03c8031000033c3337c33
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 19010295587
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2f0cffcdf334fcd03c80310fc4f3c000033cfcf0ccd
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff303cfcf330fff3f
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 19010303207
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffccfcd03c830d00000313337c33
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 19013511207
noncomputable def c2701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffccc30ef0cfcf33f3433133343c000000c000c40f2
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2701t⟩
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  decide +kernel
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 19029511207
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcc0f20c38ccd00000313f37c33
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 19061511207
noncomputable def c2703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff303c8ccd3f3403100000c00cc433e
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2703t⟩
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  decide +kernel
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 19010319207
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333fccc3f2ff340f2f0cfccd0f340f100000313334fcd
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cffff3f3ccff330fcf3f
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 19010335327
noncomputable def c2705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f40f2f0cfc0c000000c3030031
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2705t⟩
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  decide +kernel
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 19010335527
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff3cfff330ffc3333f4ffd03cbf33
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 19010375227
noncomputable def c2707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f40f2f0cc3cc000000c0330031
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2707t⟩
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  decide +kernel
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 19010375247
noncomputable def c2708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff3303cbc33f3cc3fd03f4cfd00c40000f003cc0cc4ffd
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2708t⟩
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  decide +kernel
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 19010375287
noncomputable def c2709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fccfd00003cc00c40f2
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2709t⟩
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  decide +kernel
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 19010375327
noncomputable def c2710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcccfd3ff43cc000030000c40f2
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2710t⟩
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  decide +kernel
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 19010375347
noncomputable def c2711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcccfd3ff403100003cc0cc40f2
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2711t⟩
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  decide +kernel
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 19010375367
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33233f43fd3ff403100003c00f30331
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330ffcf3f0cff3333ccff3
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 19010375387
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2fff40f20ff4cfdf3f4ffd0cc7fcc00c43cc00003c03f300f1
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30fcff3ffcccf30ccff33f3cfc3f
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 19010375427
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f0cccfd00c4c3df0f7cfd
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 19010375447
noncomputable def c2715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc3300c40000ff0cfd
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2715t⟩
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  decide +kernel
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 19010375487
noncomputable def c2716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f03cbc33f0fc03133f4ffc00003fcfff3cfd
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  decide +kernel
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 19010375527
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff33ff433133f43fc00003c000c40f2
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 19010375547
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd0fc4cfd0ff7ffc00c43fc00003c03ff0331
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330fff330fcbc33f3cfc3f
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 19010375587
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20fc4cfdf3f7ffc00003fc3ff0031
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0cc3f330fccff
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 19010383207
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd00000310fc7cfd
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fcbc3330fccff
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 19029591207
noncomputable def c2721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffccffd03c8031000030033f43ce
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2721t⟩
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  decide +kernel
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 19061591207
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff303c8cfd3ff403100003c00cc43fe
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 19010399207
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc0f2f0cccfd0000031f3f4c3f
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 19080695207
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8ccef0cc00d0000c0000c700d
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 19080775207
noncomputable def c2725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d0cf733d3f0003100000c03300331
noncomputable def c2725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff3cfff330ffc3303c8cce3f3bf33
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2725t⟩
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  decide +kernel
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 19093447227
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fffccc3ffcccfcef0cfcf303c80310cc43c000000c00c30cce
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 19093447247
noncomputable def c2727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c70f103cbf0c000030c3c30031
noncomputable def c2727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33ffc8ccef338c3f
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2727t⟩
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  decide +kernel
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 19093447267
noncomputable def c2728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f333bc3300c40000c300f2
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2728t⟩
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  decide +kernel
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 19093447287
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff203c83f23fcbf0c000030c3c30031
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0f3f33bc3303ccc3f
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 19093447327
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcccce3f38031000030c03cbc33
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 19093447347
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcccce3f38031000030c03cbc33
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 19093447367
noncomputable def c2732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33380f2033803100003000c30032
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff3330cfc333ccfcf3
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2732t⟩
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 19093447387
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcccce3f38031000030c03c8033
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 19093447447
noncomputable def c2734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff333f3bc33f3cccce3fc40f200c40000c0033c33c43ce
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2734t⟩
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  decide +kernel
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 19093447467
noncomputable def c2735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffccef3c8ccef0cc03103c8f3c000033cfcf0cf2
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2735t⟩
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  decide +kernel
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 19093447487
noncomputable def c2736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330ffcf3fccccf33fccfce33383ce00c40000c0033c03cbc33
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2736t⟩
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  decide +kernel
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 19093447527
noncomputable def c2737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff3333833103c833c00000c000c4fce
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2737t⟩
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  decide +kernel
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 19093447567
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcccce3f38031000033c03cbc33
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 19093447587
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3bc33333bcce3f3803103c8f3c000033cfcf03f2
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3ffc3f3cffff303cfcf330fff3f
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 19096695207
noncomputable def c2740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ffccfcf3ffcccce3f3830d000003103cbc33
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2740t⟩
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  decide +kernel
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 19096775207
noncomputable def c2741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff3333833d03c803100000c00cc4fce
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2741t⟩
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  decide +kernel
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 19109447327
noncomputable def c2742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8cfef0cfc0c000000c3030031
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2742t⟩
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  decide +kernel
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 19109447527
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffcfcf0cfc00003c0f0f3cfc
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff3cfff330ffc3303c8cfe3ffbf33
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 19125447227
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8cfef0cc3cc000000c0330031
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 19125447267
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff333ffbc33f3cccfe03c80fe00c40000f003cc0cc43fe
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 19125447287
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fc0f200003cc00c4cfe
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 19125447327
noncomputable def c2747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcc0f233f83cc000030000c4ffe
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2747t⟩
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  decide +kernel
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 19125447347
noncomputable def c2748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcc0f233f803100003cc0cc4ffe
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2748t⟩
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  decide +kernel
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 19125447367
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0cc80f233f803100003c00f30331
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330ffcf3f0cff3333ccff3
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 19125447387
noncomputable def c2750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf30ccff33ffcccfe3ff803100003cc03cbc33
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2750t⟩
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  decide +kernel
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 19125447467
noncomputable def c2751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f33fbc3300c40000ff00f2
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2751t⟩
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  decide +kernel
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 19125447487
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff3fbc33f0fc03103c8ffc00003fcfff0cfe
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 19125447527
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff333f833103c83fc00003c000c4ffe
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 19125447567
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe3ff8cfe03c83f2f3fbffc00c43fc00003c03ff0331
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcc3ff0ffcf3f0cff33ffccf3f
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 19125447587
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03c83f233fbffc00003fc3ff0031
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fccc3ff0ffcff
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 19128695207
noncomputable def c2756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffcf3f0cff33ffcc0f233f803100003000f34ffe
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2756t⟩
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  decide +kernel
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 19128775207
noncomputable def c2757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff333f83fd03c803100003c00cc4ffe
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2757t⟩
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  decide +kernel
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 21058271247
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc800d0c3403100000c00330331
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfccc303c8c033c0c03f
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 21058351247
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c03d00000cc00c4c32
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 21275847267
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbcf1ffc7c3100000cc00c7f31
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fcfce003830e3338c33
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 20517575267
noncomputable def c2761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cf8c3f03c803d0cf403e00c4cc00330f000000c000300331
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2761t⟩
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  decide +kernel
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 21099847267
noncomputable def c2762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03ef00cc3200000cc00c40f2
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2762t⟩
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  decide +kernel
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 21739847267
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c80313f33fccc0c7ccc0f330cc00000cc33333cc
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3fc3fbc33f0ff03e30fbcf2c3c8cf200f80fe
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 20607047267
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc3f300c03e03f80c300c803130c400c000300003300f2
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 20565447367
noncomputable def c2765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c003300c303330000030000c030c0
noncomputable def c2765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c40cccc30f0cfc30031
noncomputable def c2765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2765tll c2765tlr
noncomputable def c2765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce0038c0ef03833200c8c32f0c80f2
noncomputable def c2765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfccc330fcf03f338c03f00ff03
noncomputable def c2765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2765trl c2765trr
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765tll_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tll.values = true := by
  decide +kernel
theorem c2765tlr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tlr.values = true := by
  decide +kernel
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2765tll c2765tlr (by decide +kernel) c2765tll_closed c2765tlr_closed
theorem c2765trl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765trl.values = true := by
  decide +kernel
theorem c2765trr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765trr.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2765trl c2765trr (by decide +kernel) c2765trl_closed c2765trr_closed
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 20575047367
noncomputable def c2766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc3330000030000c000c0
noncomputable def c2766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cc7f3130cbc31f33003130c4331
noncomputable def c2766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2766tll c2766tlr
noncomputable def c2766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03333bcce000ff0e03c830e3c380ce
noncomputable def c2766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffc0ccc300ffc3f
noncomputable def c2766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2766trl c2766trr
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766tll_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tll.values = true := by
  decide +kernel
theorem c2766tlr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tlr.values = true := by
  decide +kernel
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2766tll c2766tlr (by decide +kernel) c2766tll_closed c2766tlr_closed
theorem c2766trl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766trl.values = true := by
  decide +kernel
theorem c2766trr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766trr.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2766trl c2766trr (by decide +kernel) c2766trl_closed c2766trr_closed
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 20597447367
noncomputable def c2767tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c03330c03030c00003000cc003c0
noncomputable def c2767tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc403130c7c31cf30fcc3333ccc0f33fcc
noncomputable def c2767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c2767tll c2767tlr
noncomputable def c2767trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf80f20cf8f3e0cc8f32fcc4c32f0cbf32
noncomputable def c2767trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcfc3ff0cc3ffc0ccc333fbcfef00fcc3
noncomputable def c2767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2767trl c2767trr
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2767t⟩
theorem c2767tll_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tll.values = true := by
  decide +kernel
theorem c2767tlr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tlr.values = true := by
  decide +kernel
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c2767tll c2767tlr (by decide +kernel) c2767tll_closed c2767tlr_closed
theorem c2767trl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767trl.values = true := by
  decide +kernel
theorem c2767trr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767trr.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2767trl c2767trr (by decide +kernel) c2767trl_closed c2767trr_closed
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 20607047367
noncomputable def c2768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cc0f3330cc03030c03303c0cf033000003000c30000c
noncomputable def c2768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332fcc403230cbc310cc40313f33fcc30c4f31
noncomputable def c2768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2768tll c2768tlr
noncomputable def c2768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03030fc03f3f8c033c0ff3e03f833efcc80f23cf8cfe
noncomputable def c2768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3f3cfcfc3f30c3c3ff0c0ff
noncomputable def c2768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2768trl c2768trr
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2768t⟩
theorem c2768tll_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tll.values = true := by
  decide +kernel
theorem c2768tlr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tlr.values = true := by
  decide +kernel
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2768tll c2768tlr (by decide +kernel) c2768tll_closed c2768tlr_closed
theorem c2768trl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768trl.values = true := by
  decide +kernel
theorem c2768trr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768trr.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2768trl c2768trr (by decide +kernel) c2768trl_closed c2768trr_closed
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 20610263367
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8c00df00340332f033000310000000cc303330031
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f3c30ff0c30c0ffc0f2fccc800f2303c830c3
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 20610279367
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc83332c0ccbc00d00cc8c332c00c7c0cc000c700cc0000000cc30330c00d
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fcc0fcf0c30c30f30c3fc30cc0f2f03c800f23cccbf332c03cb0003
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 20610295367
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc33203c8cc300c400d0000c00033300d
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 20610335367
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f00cc800f20c30c003100003300000330c03d
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 20610375367
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03cb33d0cc8cc3c0f40310cc4cc000000c0033033d
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 20610399367
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2330f03d00000cc00c4332
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 20680647367
noncomputable def c2775tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc803320ccc8f332f033000310000000cc303330031
noncomputable def c2775tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f3c30ff0c30c0ffc00e303cbc0f23003830c3
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c2775t⟩
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tl.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tr.values = true := by
  decide +kernel
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 20687047367
noncomputable def c2776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2fcc80f2cccb0320cc8f32c0c7ccc00c70cc00000cc3330032
noncomputable def c2776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff30cc3fc30cc03030ccc3fc3b30e3c3b00ef3c800e0c38003
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2776t⟩
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tl.values = true := by
  decide +kernel
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tr.values = true := by
  decide +kernel
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 20696647367
noncomputable def c2777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0cec03b30e330c3310cc803100000cc30c40f2
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2777t⟩
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  decide +kernel
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 20703047367
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c30c0fcc00e0c00f3003300c803320000000cc000c400f2
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 20728647367
noncomputable def c2779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20fc4ff10cc803100000cc0f30cf1
noncomputable def c2779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0cc3f33ff3fec0fb0fe0ff8cc3
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2779t⟩
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tl.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tr.values = true := by
  decide +kernel
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 20735047367
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff03e330c33200000cc00c40f2
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 20738255367
noncomputable def c2781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccfcf3fc0fc0f2330cc3f0c340310cc4cc000000c00330332
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2781t⟩
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  decide +kernel
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 20738263367
noncomputable def c2782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f10fc430d03303cc0000cc03f00031
noncomputable def c2782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3fccffcfff03f0fc8cc33f0cc3f
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2782t⟩
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  decide +kernel
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 20738271367
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2330f03f00c430d0000cc00330332
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 20738279367
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83310c340cc00000c03300031
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccff03f030ccc300fcc3f
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 20738295367
noncomputable def c2785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccfcf3f330f03f30fc30d0cc80cc0000cc000c40f2
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2785t⟩
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  decide +kernel
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 20738303367
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccfcf3f330f03f30fc30d0cc80cc0000cc000c40f2
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 20738319367
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20cc430d0cc80cc00000c03300031
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f30fc33fccfc03f0c0c0c3330f03f
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 20738335367
noncomputable def c2788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2330f03f00c433d0000cc00330332
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2788t⟩
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  decide +kernel
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 20738359367
noncomputable def c2789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2330f03f00c433d0000cc00330332
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2789t⟩
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  decide +kernel
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 20738375367
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccfcf3fc0fc0f2330cc3f0cf40310cc4cc000000c00330332
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 20738383367
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f10cf433203303cc0000cc03f00031
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff0ff33ff3ff30ff33f330cfc3c0fcf3f
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 20738391367
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccfcf3f330f03f30fc33d0cc80cc0000cc000c40f2
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 20738399367
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83310cf40cc00000c03300031
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccff03f030ccc300fcc3f
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 21192647367
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3320fc73f103c4031c0c70f13f33ccc0f300cc0003c0c3333fcc
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff33cc30e3c38ff233c83f23038ff3
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 21215047367
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33cc0f2303803f0cc40cc00c7c0c00000c0fc30332
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 21237447367
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3e33cc0310003c0c0330332
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 21243847367
noncomputable def c2797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbfcc00c43320333ccc0003c0cfc303cc
noncomputable def c2797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccf330f8f3e03f8ff3
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2797t⟩
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tl.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tr.values = true := by
  decide +kernel
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 21247047367
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f333fcc00c7f0c00003c0f0300cc
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccf303c8c3e3cf8ff3
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 21250303367
noncomputable def c2799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc33203c8cf30034c0d00000cc00c7c0d
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2799t⟩
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  decide +kernel
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 21250319367
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f233cfc0d00000cc00c4332
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 21250335367
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc33203c8cf300c4c3d0003c000333c3d
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 21250383367
noncomputable def c2802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f403100000cc0f303f1
noncomputable def c2802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fccc3f33fc3f2fff433203c8cf3
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2802t⟩
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  decide +kernel
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 21250399367
noncomputable def c2803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3fcc0f233ccc3ffff7c3df3f43cc00000cc00c4332
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2803t⟩
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  decide +kernel
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 21327047367
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2fcc80f2cccbc320cc8f32c0c7ccc00c70cc00000cc3330c32
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3ccc3fc3cfc3303cccf3fc3b30e3c3bc0ef3c8c0e0c3b033
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 21333447367
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc00ef038cf300c43320000c0c03300f2
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 21343047367
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0e33cc33200000cc00c40f2
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 21365447367
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ffcfbc3e0cf8cf30cc80310cc40cc00000c033300f2
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 21375047367
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3fcfffe33ccc3ff0f833203c83cc00000cc00c7cfe
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 21397447367
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33ccc3ff0fc33203c8ccc00000cc00c430e
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 21400647367
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33ccc3ff0fc33203c8ccc00000cc00c430e
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 21407047367
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3bf0e0cc80f20c3bccc00c40cc00000c03330331
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc03f30ffc3ffccccf330cfc333ccfcf3
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 21429447367
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fc33e33cfc3f0cc80310cc40cc00000c033300f2
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 21432647367
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f10cc80f20f30fcc00000cc3330031
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f33ccff330fff3f
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 21439047367
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f03cccf3f0fc33203c8ccc00000cc00c433e
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 20674247387
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0cc3f00c400003300f2
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 21035847387
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e03cbcf23cc8c32f0cbf320cc7ccc00c40cc00000c03330032
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcc330fc33f3c0fc030c0ff3ef0f8f3e300ff03
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 21186271387
noncomputable def c2817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20ccc0310000cc0033030d
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2817t⟩
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  decide +kernel
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 21186351387
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f33c8333f0fc33d00c433103300000300cc033300f2
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 21186359387
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f20ccccf303300310000cc0f03033d
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 21259847387
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3b00f2303cb00323c3c40032003c830f1c00c4f0313033000000033300cc000c730f1
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0fc33330c0ff03330c0cc033330cccc3ce00f3b03ce30338c00e0033b00ce0c33833ce
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xccc00), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 21291847387
noncomputable def c2821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccc3f0ff8cfef3fbc3303c8cf1f0c803100000ccf0c7c3e
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2821t⟩
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  decide +kernel
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 21314247387
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc33330fc33f03c80310cc40cc00000c03330cf2
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 21378247387
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fccf330fc33f03c80310cc40cc00000c03330333
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 21058271427
noncomputable def c2824t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f0c0fc00f200c34c032cc00c00fc000c430c000000f0000c0f0300d
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2824t⟩
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824t.values = true := by
  decide +kernel
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 21698271427
noncomputable def c2825tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc03f0303ccc0f0f03c0cf0333c000000f000fc000f3c0
noncomputable def c2825tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc037c3fc000c7003100ff303fcf03f030fccc3f0c3fc
noncomputable def c2825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c2825tll c2825tlr
noncomputable def c2825trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f2303c8c032f00c800f2f3c343f0d03c370f0d33c373f0d
noncomputable def c2825trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fcc0fff03fc30ffcc0cc303f00fcb03f230fcb303f
noncomputable def c2825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c2825trl c2825trr
noncomputable def c2825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2825tl c2825tr
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c2825t⟩
theorem c2825tll_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tll.values = true := by
  decide +kernel
theorem c2825tlr_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tlr.values = true := by
  decide +kernel
theorem c2825tl_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c2825tll c2825tlr (by decide +kernel) c2825tll_closed c2825tlr_closed
theorem c2825trl_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825trl.values = true := by
  decide +kernel
theorem c2825trr_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825trr.values = true := by
  decide +kernel
theorem c2825tr_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c2825trl c2825trr (by decide +kernel) c2825trl_closed c2825trr_closed
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2825tl c2825tr (by decide +kernel) c2825tl_closed c2825tr_closed
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 20546279427
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31c3f0cfcf3f3c3c0003c0030f00fc
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3cb00330ff0f23037c0d03c8cf2
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 20866279427
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc3f30340f2000c0fc00c7c000000c0030f000d
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 21058279427
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4f3c03f00310303cc00003c00fc00c3c
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cff0c300fcc3f300f3033c340f2c00cf03
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 21506279427
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0031ff00c3c3cf3cc00f03f000003c003300fc0
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3fc3cc3f3cfcf033ccccf0d303430d03c80f3
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 21698279427
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f0fff3f33fccc3fcccf0f33c340f2c0cccf3
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 20482295427
noncomputable def c2831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf230fc0310034c0d00f0c3c0000c00f0000fc
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2831t⟩
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  decide +kernel
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 20482303427
noncomputable def c2832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0034c0d03c80fc0003c0030f0031
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2832t⟩
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  decide +kernel
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 20485511427
noncomputable def c2833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f200380fc0003c0030f0031
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2833t⟩
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  decide +kernel
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 20488711427
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f200380fc0003c0030f0031
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 20501511427
noncomputable def c2835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f200380fc0003c0030f0031
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2835t⟩
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  decide +kernel
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 20504711427
noncomputable def c2836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f200380fc0003c0030f0031
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2836t⟩
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  decide +kernel
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 20520711427
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30fcc0d03c803e03f00310003c0030f0c31
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 20533511427
noncomputable def c2838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03e30fcf0d0cc4c0d03c80fc30f0f3c0300000f003f00f300031
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2838t⟩
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  decide +kernel
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 20539911427
noncomputable def c2839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f200f80fc0003c0030f0031
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  decide +kernel
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 20482319427
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03f30fcf0d0cc4c0d03c80fc30f0f3c0300000f003f00f300031
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 20511143427
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31f0c4c3c3cf00fc0303cc00003c00fc03fc0
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfccce3f38c3f30f4f3dfcc7cf1ffc40f2
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 20543143427
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31f0c4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f0ffccfe3ff8c3f30f4f3dfcc7cf1ffc40f2
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 21058351427
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3ff0c8c3df0f40f2f3f00fc33f0c3c0003c00f0f0031
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 21698351427
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0ccc3f33ffc3200c4c3df0f40f2
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 21058359427
noncomputable def c2845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f40f2f00c0fc0003c0030f0031
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2845t⟩
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  decide +kernel
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 21698359427
noncomputable def c2846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c0003c0030f00fc
noncomputable def c2846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fc0f200c4c3df0f7c33
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2846t⟩
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  decide +kernel
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 20482375427
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3d03c80fc0003c0030f0031
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 20482383427
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43f10ff0ffcfff00fc33f0c3c0003c00f0f3cfc
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03c83f230fc3fd3ff4cfdf0f40fdf3f7ffd
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 20482399427
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3d00c433130f40f2
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 21058271447
noncomputable def c2850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f0c0fcc032003cb3003000c4300d0000030c0003f0030d
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2850t⟩
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850t.values = true := by
  decide +kernel
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 20546279447
noncomputable def c2851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff00330fccf203cb0f2f3c8c0d00c703133f000003f30fcf3f3c0d
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2851t⟩
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  decide +kernel
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 20866279447
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2000f00300c400d0000c0003f0c0d
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 21058279447
noncomputable def c2853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03f30fcf03300f303c30c0f23034f0d00c400003000fc0cc7003
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2853t⟩
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  decide +kernel
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 21506279447
noncomputable def c2854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c43313034fc00000cc00f000fc
noncomputable def c2854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0fcf3f330fc0f303cb033cccf0f3
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2854t⟩
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854tl.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854tr.values = true := by
  decide +kernel
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 21698279447
noncomputable def c2855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c0d3c3403100003c003f0331
noncomputable def c2855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cff3f3cccf0f333ccff3
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2855t⟩
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tl.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tr.values = true := by
  decide +kernel
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 20511143447
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100000c003f3c31
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfccce30f4f3d03c8fce
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 20543143447
noncomputable def c2857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc403100003c003f3c31
noncomputable def c2857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cfccfe30f4f3d03c8ffe
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2857t⟩
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tl.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tr.values = true := by
  decide +kernel
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 21058351447
noncomputable def c2858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0c80f2f00c03130f4cfc00000fcf3f3c3d
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2858t⟩
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  decide +kernel
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 21058359447
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400003f0c3d
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 21698359447
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc00c7cfc00000fc33f03fc
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc3333f7cfd03c8c3f
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 21061447467
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3f03c8c0e033803130c403c000300003f0c32
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 21701447467
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c703130c7ffccff0ffc00c7cfcc3f0cfcc0f0000c00003c03f03fc
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0ccccef338c3f0338c0ef038cf203cb0f2f3cb0ce
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 20559047467
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff00330fcc0e33cbcf2f0380f200c703133f000003f30fcf3f30f2
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 20943047467
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0cc4f3103c803100000c003f0c31
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cff0c3033b003cc0c03f
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 21071047467
noncomputable def c2865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03f30fcf03300f303c30cf0e03c8c0e00c400003000fc0cc7003
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2865t⟩
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  decide +kernel
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 21583047467
noncomputable def c2866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33c4ff103c803100003c003f0331
noncomputable def c2866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f03ff0f30f3b033cccf3f3
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2866t⟩
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tl.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tr.values = true := by
  decide +kernel
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 21711047467
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c380f2303803100003c003f0331
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f3cff3f3cccf0f333ccff3
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 20565447467
noncomputable def c2868tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3f03c00cf0303c00003c000000f0f03c
noncomputable def c2868tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c400313c0c4f0fcfccf000fc0c3f3f0fc
noncomputable def c2868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c2868tll c2868tlr
noncomputable def c2868trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03bf0f20c03830f23c0cbf032003c8f0f2
noncomputable def c2868trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc303f3c0fcf0030c338f0cefc33bf003
noncomputable def c2868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c2868trl c2868trr
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2868t⟩
theorem c2868tll_closed : every (GhostNGram.checkLocal c2868M c2868S 2) c2868tll.values = true := by
  decide +kernel
theorem c2868tlr_closed : every (GhostNGram.checkLocal c2868M c2868S 2) c2868tlr.values = true := by
  decide +kernel
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 2) c2868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c2868tll c2868tlr (by decide +kernel) c2868tll_closed c2868tlr_closed
theorem c2868trl_closed : every (GhostNGram.checkLocal c2868M c2868S 2) c2868trl.values = true := by
  decide +kernel
theorem c2868trr_closed : every (GhostNGram.checkLocal c2868M c2868S 2) c2868trr.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 2) c2868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c2868trl c2868trr (by decide +kernel) c2868trl_closed c2868trr_closed
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 2) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 21013447467
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c0ef00c031000003c03f0c32
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 21077447467
noncomputable def c2870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c0ef00c031000003c03f0c32
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2870t⟩
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  decide +kernel
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 21269447467
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7c3103f0cfcf3f033c3cf0c3c000003cf0f3f3c
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcccef33bc33f3c8c0ef0c80f233cbc0e
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 21653447467
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc00c7f3c03f0cfcf0f033c000003c30f0f3c
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcccef33bc33f3c8c0ef0c80f233cbc0e
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 21717447467
noncomputable def c2873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00310ff0cfcf3f0ffcfcf033c3cf0c3c000003cf0f00fc
noncomputable def c2873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ff33bc33f0fcc0ef038cf2f0c80f2f3c8cce
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2873t⟩
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tl.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tr.values = true := by
  decide +kernel
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 21275847467
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f3c7ff100cbc3100000fc00c7f31
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f30ccf3330fccce303830e3c38fce
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 20517503467
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30340f230f80310003c0003f000d
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 20517519467
noncomputable def c2876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc03f30fcc3e3c340f23cf833103f00310300000f003f00f300c0d
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2876t⟩
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  decide +kernel
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 20517575467
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f230f80310003c0003f0c3d
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 20517583467
noncomputable def c2878tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22f8d5757acbbe355d5eb22f881157acbbe20455eb013b81157ac000155b66722f880004200000000040013b800040800000136672ef88000420
noncomputable def c2878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f178008ac59dde0022b162f8d5755bdbbe355d56f413bd5755bd8be204556f6ef881155bd00000008a0400022ab2810000baaca0413b81155bd
noncomputable def c2878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84780996524) c2878tll c2878tlr
noncomputable def c2878trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55653820026000aed8009a2abadd0026baaeb7400000453820000045573400055755cd9dde8aaeb15f17aeabac59ddebaaeb140098008add
noncomputable def c2878trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xebaada5e777aeab8d6000e0009a5c003a2ab6977c5e8aae35a777a2ab8d60026baaeed9f1780088d69dde0022359f17aeab8d6
noncomputable def c2878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2586491830) c2878trl c2878trr
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136648366789) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155d408aaeab455600200010000), (unpackWindows 7 3 5 0x9dc009ddf18be33bbdf178000), c2878t⟩
theorem c2878tll_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tll.values = true := by
  decide +kernel
theorem c2878tlr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tlr.values = true := by
  decide +kernel
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84780996524) c2878tll c2878tlr (by decide +kernel) c2878tll_closed c2878tlr_closed
theorem c2878trl_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878trl.values = true := by
  decide +kernel
theorem c2878trr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878trr.values = true := by
  decide +kernel
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2586491830) c2878trl c2878trr (by decide +kernel) c2878trl_closed c2878trr_closed
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136648366789) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 20517599467
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7fc003f3cc00003c00fc003c0
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3e30f4f3d03c8f3e
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 20520719467
noncomputable def c2880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3e33fbc3100000fc00c7c0d
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2880t⟩
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  decide +kernel
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 20520799467
noncomputable def c2881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fc0f230f8cfe00c7c3100000fc0ff3c3d
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2881t⟩
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  decide +kernel
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 21099847467
noncomputable def c2882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00c031f0c8cfc00000fcf3f00f2
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2882t⟩
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  decide +kernel
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 21739847467
noncomputable def c2883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3f33ffcfef0f8cfef0cc0f200c7c323ff000003f03fcfff0c3e
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2883t⟩
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  decide +kernel
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 21103047467
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f00f2
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 21743047467
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff3ffc00c7cfc00000fc33f03fc
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33f0f8cfef3f8c3f
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
