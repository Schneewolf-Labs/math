import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c1735M : Machine 4 := unpackMachine4 761588667
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ffbffef0f8ffd03cbcfe00f40310fc4cfc0000c003ff0cfd
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 764788667
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffef3fbc3e33f83fe03c803100f4cfc0000c003ff03f2
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 3267188687
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cb3fd03cb0fdc0f40fd0ff7031fff0031f3f00003000cfc3ff003d
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fff3f03c3cfcfcfff20fcf3f2f3c83f23fc8ff3
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 5827188687
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf200cf0f2c0f40f233c8031c0c4cfc0000c00f3f003d
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c00ff03cff30fcf3f3ffcc0cf
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 12227188687
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0330fcc00f00c403d0000c0033f00f2
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 21187188687
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc0f20fcc0310000c0033f003d
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 25027188687
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff03c803100f4cfc0000c003ff03f3
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 774388447
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f40f20f380310000c00033003d
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 774388627
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f303c8c3d33f40ce00c4c3c03f3c000000c0000f003d
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 774388647
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf383f303c8c3d33f40ce30c40fc00c7c000000c0000f003d
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 3343988407
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c83ce0fcc03d0000c0000c4cfd
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 4623988407
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3200f4c3d33f40310000c00f000c31
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f3003c03300380ce0f380f3
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 5903988407
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0fcc00f0f380f2033803330f4c3100f7c000000c0000c4cfd
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 16143988407
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff0f380f203383f330f4c3100f7c000000c0000c4cfd
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 17423988407
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303b0f233c8c3233f7cfd03cb03d30c403d00c40003003c00c0c4c3d
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcff300fc0ff0fccfcec0cc3cec338ccecf3b3f3
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 18703988407
noncomputable def c1750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3d00c70310000c00f003c31
noncomputable def c1750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3b0ce333bcce33cbcf2f3f40f2c3c80ce
noncomputable def c1750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1750tll c1750tlr
noncomputable def c1750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcff3ffcc03ff0cc3f33f3bfce30cf3f3
noncomputable def c1750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c1750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1750trl c1750trr
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1750t⟩
theorem c1750tll_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tll.values = true := by
  decide +kernel
theorem c1750tlr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tlr.values = true := by
  decide +kernel
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1750tll c1750tlr (by decide +kernel) c1750tll_closed c1750tlr_closed
theorem c1750trl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750trl.values = true := by
  decide +kernel
theorem c1750trr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750trr.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1750trl c1750trr (by decide +kernel) c1750trl_closed c1750trr_closed
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 799988527
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30f0cfc33ccc0030c0c0000c003c03c0c
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c83ce0ccccfd33c4ff100f4ffd
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 799988547
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7fcc00c4cf1f033f0c0000c003c03ccc
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303383ce0cccffd30f4f3d33f40f2
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 799988727
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c03f00f000000c003303c3c
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3f33ff40f20f3803d0cf4cf100c43313fc4cfd
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 799988747
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30f383333ff403d33f40f233c7ffc00c7c3c0000c00f3f0ff1
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 806388627
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4cfc00c4c3c0000c00f003c3c
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfe0ff80fef0f4cfd03c8cfe
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 806388647
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d33f0031f0c4c3c0000c00f003c3c
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfe0ff80fef0f4cfd03c8cfe
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 5932788407
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3d00c70310000c00f000c31
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8c3ef0f80fec3c8cf2f3f7c3203cbcf2
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff33ffbffef3f83fecff8033
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfc03c0cfc33fccf
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 12332788407
noncomputable def c1758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3100f7fc000c4c313c03f000000c00f003cc0
noncomputable def c1758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbf3203cbcf233f4ffdf0f4f3dfcf7c32
noncomputable def c1758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1758tll c1758tlr
noncomputable def c1758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3fe3ffbffe03f8cfef0f8f3efcfbcfe
noncomputable def c1758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3cf0f003cc0ff03ff0f
noncomputable def c1758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1758trl c1758trr
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1758t⟩
theorem c1758tll_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tll.values = true := by
  decide +kernel
theorem c1758tlr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tlr.values = true := by
  decide +kernel
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1758tll c1758tlr (by decide +kernel) c1758tll_closed c1758tlr_closed
theorem c1758trl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trl.values = true := by
  decide +kernel
theorem c1758trr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trr.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1758trl c1758trr (by decide +kernel) c1758trl_closed c1758trr_closed
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 18732788407
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8c3df0f4cfd00c7c310000c00f00003d
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f3f0fccfff3f83fef0f80fe33fbc33
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 22572788407
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffdfff7c3200f4cfd0000c0000c43fd
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83f333fc3fef0f8cfef3f8ffe
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 3375988407
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff70fd33f43fd00f703d0000c0000c40fd
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccccf0f3cff203c8cf20fc83fe
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 4655988407
noncomputable def c1762tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3d00c70310000c00f003c31
noncomputable def c1762tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fef3cb03e03fb0f2f3f703203c8cf2
noncomputable def c1762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1762tll c1762tlr
noncomputable def c1762trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcccf3f3cc3f33ffbffef3f83fecff8c33
noncomputable def c1762trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfffccc0ff03fccf
noncomputable def c1762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1762trl c1762trr
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762tll_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tll.values = true := by
  decide +kernel
theorem c1762tlr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tlr.values = true := by
  decide +kernel
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1762tll c1762tlr (by decide +kernel) c1762tll_closed c1762tlr_closed
theorem c1762trl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762trl.values = true := by
  decide +kernel
theorem c1762trr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762trr.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1762trl c1762trr (by decide +kernel) c1762trl_closed c1762trr_closed
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 5935988407
noncomputable def c1763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3d00c70310000c00f000c31
noncomputable def c1763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb0fe33fbcfe33cbcf2f3f40f2c3c80fe
noncomputable def c1763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1763tll c1763tlr
noncomputable def c1763trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff3ffcc00fc0cc3f33ffbffe00cf3f3
noncomputable def c1763trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff03c0cfc33fccf
noncomputable def c1763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1763trl c1763trr
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1763t⟩
theorem c1763tll_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tll.values = true := by
  decide +kernel
theorem c1763tlr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tlr.values = true := by
  decide +kernel
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1763tll c1763tlr (by decide +kernel) c1763tll_closed c1763tlr_closed
theorem c1763trl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763trl.values = true := by
  decide +kernel
theorem c1763trr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763trr.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1763trl c1763trr (by decide +kernel) c1763trl_closed c1763trr_closed
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 11055988407
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3ef0f4cfd03cbc3100f7c000000c0000c4c3d
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03cccf33cc3f3303c3fe30cccfe0cf80fef3fbc33
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 12335988407
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f403130c4f313c03f000000c00f003cc0
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f333c00f303c30f0ff803333f40f203f83f3
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 16175988407
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00f4c3df0f40310000c00f003c31
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3ff0fc3fe03f8cfef3f83f3
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 17455988407
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8c3df0f4cfd00c7c310000c00f00003d
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0ffbc3303f8cfef3f83f3
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 18735988407
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00f4c3df0f40310000c00f003c31
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fccc3ff0fc3fe03f8cfef3fbc33
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 825588427
noncomputable def c1769tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e293bee931b8a000aa4ca628002a93314a0000528000000004000028000508c51a00014a0b8a000aa4c
noncomputable def c1769tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa9df1b28dc5f73a5ca5317dce97294c0153a5ca6293bee93005c0153a5ca370054e97005c5f73a5c
noncomputable def c1769tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1892552784460) c1769tlll c1769tllr
noncomputable def c1769tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13bee6540004efb2810000002a65714a6e77c6cc528a9df1b0002ee77c6cc51bb9df1b00000002281
noncomputable def c1769tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x162054eef5b8a4efb9b5a6293bee6d698a000a9b500137dcee74b8a000a9b56e28002a6d4b8a4efb9b5
noncomputable def c1769tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209351069) c1769tlrl c1769tlrr
noncomputable def c1769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386223590508) c1769tll c1769tlr
noncomputable def c1769trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e293bedb45b8a000a6d1a6280029b46948df73bbda522054eef4058df73bbda3637dceef4b8a000a6d1
noncomputable def c1769trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc528a9df718002aa77dc6c51aa9df7180002a77da6a6293bedb44000015338200017dcce080006e77da6
noncomputable def c1769trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1892552783569) c1769trll c1769trlr
noncomputable def c1769trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc529b9be38c002ee6f8e3c51bb9be38f146aa6f8e30001b99d20c002aa6f8e3c528a9be38e94c5f737d201717dcdf4a8dc5f737d2a370054df4b146ee77dc6c529b9df71805c01537d2a530054df480002a67483
noncomputable def c1769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 786922950) c1769trl c1769trr
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2806896737213) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x13bef73baa77bee6054c0050000), (unpackWindows 10 3 5 0x294c51b801714c51b8a1714c5298a340028000), c1769t⟩
theorem c1769tlll_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tlll.values = true := by
  decide +kernel
theorem c1769tllr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tllr.values = true := by
  decide +kernel
theorem c1769tll_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1892552784460) c1769tlll c1769tllr (by decide +kernel) c1769tlll_closed c1769tllr_closed
theorem c1769tlrl_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tlrl.values = true := by
  decide +kernel
theorem c1769tlrr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tlrr.values = true := by
  decide +kernel
theorem c1769tlr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209351069) c1769tlrl c1769tlrr (by decide +kernel) c1769tlrl_closed c1769tlrr_closed
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386223590508) c1769tll c1769tlr (by decide +kernel) c1769tll_closed c1769tlr_closed
theorem c1769trll_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769trll.values = true := by
  decide +kernel
theorem c1769trlr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769trlr.values = true := by
  decide +kernel
theorem c1769trl_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1892552783569) c1769trll c1769trlr (by decide +kernel) c1769trll_closed c1769trlr_closed
theorem c1769trr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769trr.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 786922950) c1769trl c1769trr (by decide +kernel) c1769trl_closed c1769trr_closed
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2806896737213) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 825588467
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f403df0f4ff1f3c43f1ffc40313f33fcc33300003003c0cf330cf1
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccf3f3ccffe0ffb3fefff8cfec0fb0fe03c8ffdfff70320fcbcfe
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 825588627
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f43f1fff003100f4cfcf3f3c000000c00f0f0ffc
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f3f3f83fe3ff83f203fbffd0ff4ffd03c8cfe
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 825588647
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc403df0f4ffc0000c0033f0031
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f83fe3ff80f20ff4ffdfff43f2
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 825588667
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ffbffef0f8ffd03cbcfe00f40310fc4cfc0000c003ff0cfd
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 838388447
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cbc0f2c00f400f2c03c80031c00c4c00c000003000f0030003d
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfc3f30cfcf33f300fcf03f3cc338f0cefc338c3f3
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 838388467
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300310c0c4c00cf003000313c000000c00000c0000c003000c
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c800f2c03c8c0f2cc0f40032000f7003d0c0f70032
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf30ce3c33bf0ce3033bc0cecc03800cec033830ce
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3c0fccc3f3303cfc0f300fcfc3f3
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 838388527
noncomputable def c1776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233380310000c00c03003d
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  decide +kernel
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 838388547
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0fcc0f200f4c3d033b00c00c7c000000c000030c31
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 838388647
noncomputable def c1778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4c03cf00f0003c0000030003c003003c
noncomputable def c1778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cb303d003cb003d0c0c73031000f4303d
noncomputable def c1778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1778tll c1778tlr
noncomputable def c1778trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33830cecc338c0cef03c800cec033bc0ce
noncomputable def c1778trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c1778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1778trl c1778trr
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1778t⟩
theorem c1778tll_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tll.values = true := by
  decide +kernel
theorem c1778tlr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tlr.values = true := by
  decide +kernel
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1778tll c1778tlr (by decide +kernel) c1778tll_closed c1778tlr_closed
theorem c1778trl_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778trl.values = true := by
  decide +kernel
theorem c1778trr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778trr.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1778trl c1778trr (by decide +kernel) c1778trl_closed c1778trr_closed
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 838388727
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383f300f433d03cb03cccf0f000000c003300031
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 838388747
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc00c73fcf3f03fc3ff00fcc3f303c0000c00f0f0cfc
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30fc8cce0f383fd3ff403d0fc4ff133f40f2
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 838388787
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f403130c7c31f00003c0003000300303c
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f333cfcf30338cce03c8c0ef03bcce
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 3401588407
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f403d0000c0000c703d
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfce0fccff203c8cf20fc8cce
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 4681588407
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30f3ccf20338cce00f703d0000c0000c40f2
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 5961588407
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcccce00cc00f03cb03d30c80310000c0000f4cf2
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 8521588407
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf403dc0f4f000000c000c00031
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfce0fccff2cff40f233c8cce
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 9801588407
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433100f703d3300fc00000c003c00031
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3338fce0fcccf2c3f73fd03c8ff2
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 12361588407
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc3f33338cf23fc8fcecff703dc3f40310000c0000f40f2
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 16201588407
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff70fd33f43fd00f703d0000c0000c40fd
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f38fce0fccff203c8cf20fc8cce
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 17481588407
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf233383f300f703d0000c0000c40f2
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 18761588407
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0c80f233c803d0000c0000c703d
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 21321588407
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40310cc403d33003c00000c003c00fc0
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccce3f383f303c8cf2ccf70fdcff4ff2
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 23881588407
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f383f33fc8cf20fc8ccecff703dc3f40310000c0000f40f2
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 25161588407
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff3338cf23fc8fcecff703dc3f40310000c0000f40f2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 3407988407
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0f2cff40f233cb0fdc0f40fdc0c4000300003100f43fd
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33fff3c03c3cfcfcffce0fcfcceffc8cce3f38ff3
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 8527988407
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce0fcc03d0000c0000c40f2
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 16207988407
noncomputable def c1796tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c403dc0f40310000c00f003031
noncomputable def c1796tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33bcf2033b0f233f7cfd03c8cf2
noncomputable def c1796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1796tll c1796tlr
noncomputable def c1796trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccfcef3383cecf3bfce
noncomputable def c1796trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff00ff03f03fc3ff
noncomputable def c1796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1796trl c1796trr
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1796t⟩
theorem c1796tll_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tll.values = true := by
  decide +kernel
theorem c1796tlr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tlr.values = true := by
  decide +kernel
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1796tll c1796tlr (by decide +kernel) c1796tll_closed c1796tlr_closed
theorem c1796trl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trl.values = true := by
  decide +kernel
theorem c1796trr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796trr.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1796trl c1796trr (by decide +kernel) c1796trl_closed c1796trr_closed
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 21327988407
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33f03c8cce0fcc03100f4f000000c00330033d
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 854388647
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31f0c4f3cf0f033cfcf0f00fc03c000000c000c03cc0
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383f303c80ce333bc3d3cf403d33c7cf130f7f3d
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 870388427
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c7c0c00c7c0000030003000c0c
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3f80f200f4c3df0f40fe
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 870388467
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c403d30f4c0c0000c00f003c0c
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3cccfe03cbc3e03fbcfe
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 870388527
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03d03c8cfe3033c0c0000c000030031
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 870388547
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0fccc3d03c80fef0300310000c00303003d
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 870388567
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83f330f80f200f80fe00f7c0c00c7c000000c003030c3d
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 870388627
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83f303fbc3d03c8cfe00f7c3c00c7c000000c0030f0c3d
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 870388647
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfe03c8c3df0f40fef0c7c3c00c7c000000c0030f003d
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 870388727
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfc33003c00000c003c00fc0
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f233f8ffe0cc403d3ff3ffc00c433d
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 870388747
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3ff3ffc00c4cfc0000c00f0f3cfc
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff83f20ff4ffd03c8cfe
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 870388767
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f80310000c00f0f003d
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 873588407
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f233f803d0000c0000c7c3d
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 22636788407
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff7ffdf0c803d0000c0000c43fd
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff83f333fc3fef0f8cfef3f8ffe
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 2159988407
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4c31f0c7c0000030003000031
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f3303ccfef0f40f203fbcfe
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 3439988407
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcf20fcb0f2cff40f233cb0fdc0f40fdc0c4000300003100f43fd
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fff3f03c3cfcfcfffe0fcfcfeffc8cfe3ff8ff3
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 14959988407
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33f83f3f0f403d30f7c000000c0000c40f2
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 16239988407
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0fccc3f33f80f203fbcfe30f7c3100f7c000000c0000c7c3d
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 22639988407
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20ff4ffd03c803d0000c0000c4cfd
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffe0fcccff
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 886388627
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33f3cfcf0f0fc0ff03f3cf303f003303c000000c003c003c0
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3f8ffe03fbf3d03c8cfe0cf4c3df0f4331fff003100f4f3d
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 2179188427
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0c403dc0f40ccc33000c0000c00c030031
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf3fcfff3f3c83f3cfccccf
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 2179188447
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb03100f703d03330cc0000c00c030031
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf3fcfff3f3c83f3cfccccf
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 2179188487
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f200f703dc3cb0cc00c700c0000c000333031
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f330cfc33cfcc00f
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 2179188527
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fcc0310000c00c03003d
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 2179188587
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc33f0cc3f300c403d0000c00c0300f2
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 2179188667
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cb00f2303cb3032c00f43032003cb0031f00f00031c00f000000c000003c300f0003d
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cfcc33cf0cff033f00cf3033c30cffcfcf33f33cfcfc3f3c0fccc3f30cfcc00cf
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 2179188687
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c33f30333c0cff033000c4003d000003000300f000f2
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 2179188727
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccf00f433d03cb03cccf0f000000c003300031
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 2179188767
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fccff00fc0000c00c0f30fc
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff203c8cf20fc83f3
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 3459188407
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f403d0000c0000c703d
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff203c8cf20fc83f3
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 4745588407
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2c0380f2c3c8cf2c0c403d0000c0000c703d
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf3fcfff3c3383f3cfccccf
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 4758388407
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00e0fcc03d0000c0000c40f2
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 4777588407
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c8c3df0f70f200f703130c7c000000c0000c703d
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf3fcc3f3cfcccfe03fb0fef3fbff3
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 4790388407
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccf03cb03eccf803100f4f000000c00330033d
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 8579188447
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c003c003f00cfc003c00000003000cc0033c00
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc31000c4c031030c730cc0f030030c0fc333ccc
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2030f4cc3d33cf4003d003c40cf130fc4c03d
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3c3ccf00f3c03f3cc3c83cf2cf3c830cf
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 4 3 2 0xcc3300), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 2) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 8579188587
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf200cc30c00c403d0030c0c0000c003c03c0c
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0ff03ff0ff3cc3f3f0ccf33fccc00f
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 14979188447
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb03100f703d3333ccc0000c00f030031
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff3fcfff3f3c83f3cfcccff
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 14979188487
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f200f703dc3cbccc00c7c0c0000c003333031
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcff3ffcc3f330cfc33cfcf03f
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 14979188527
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03d03c83f33033c0c0000c000030031
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 14979188667
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f20fcccff00c403d0000c00f0f3c32
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 14979188687
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03cbc330fcc0310000c00f0f003d
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 14979188727
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfc33003c00000c003c00fc0
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0f20fcccff0cc403d3ff3ffc00c433d
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 14979188787
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f20fcc0310000c00f0f003d
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 16265588407
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3f4cfdf3f703df0f40310000c0000f40fd
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3f383f333fcff23338cf2fff40f20fc83ce
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 16268788407
noncomputable def c1841tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f403dc0f4c3d00c70310000c00f003c31
noncomputable def c1841tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcef3c800ec03b0f2f3f403203c8cf2
noncomputable def c1841tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1841tll c1841tlr
noncomputable def c1841trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff380f3c3cf3ce333bcce0f38fce
noncomputable def c1841trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3fcfff330ffcff
noncomputable def c1841tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1841trl c1841trr
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1841t⟩
theorem c1841tll_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tll.values = true := by
  decide +kernel
theorem c1841tlr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tlr.values = true := by
  decide +kernel
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1841tll c1841tlr (by decide +kernel) c1841tll_closed c1841tlr_closed
theorem c1841trl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841trl.values = true := by
  decide +kernel
theorem c1841trr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841trr.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1841trl c1841trr (by decide +kernel) c1841trl_closed c1841trr_closed
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 16271988407
noncomputable def c1842tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c403dc0f40310000c00f003031
noncomputable def c1842tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccef3c80cec33b0f233f7cfd03c8cf2
noncomputable def c1842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1842tll c1842tlr
noncomputable def c1842trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfccff3ffcffce0f3b3ce3f383f3
noncomputable def c1842trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c1842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1842trl c1842trr
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1842t⟩
theorem c1842tll_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tll.values = true := by
  decide +kernel
theorem c1842tlr_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tlr.values = true := by
  decide +kernel
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1842tll c1842tlr (by decide +kernel) c1842tll_closed c1842tlr_closed
theorem c1842trl_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842trl.values = true := by
  decide +kernel
theorem c1842trr_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842trr.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1842trl c1842trr (by decide +kernel) c1842trl_closed c1842trr_closed
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 16281588407
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcccfffcf40f2333803df0f4f000000c0000c433d
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 16284788407
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf331000f4f031ff30000313f0c7fc00fcc03f0000000030000f003f0c0
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fc303f003cc03f30f0fc030e0c3380c323f0f4f33d003c83cce
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 16297588407
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03c8cfe0fcc03d0000c0000c7c3d
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 16300788407
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfef0f8cfe0fcfc3df0c80310000c0000f40f2
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 16303988407
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3ff0ffcfe03f8cfe0fcfc3d00f4c3d00c40003003c00f0c40f2
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 16313588407
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff33f80f20fc8ffe0ff7c3df3f40310000c0000f7ffd
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 16316788407
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ff83f233f8ffefff7c3df3f40310000c0000f40f2
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 16319988407
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f403d0000c0000c7c3d
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffe03c8cfe0ff83f3
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 17545588407
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2f0380f2c3c8cf2c0c403d0000c0000c703d
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff3fcfff3f3383f3cfcccff
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 17577588407
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff3f83f303f80f2f0f8cfe30f7c3100f7c000000c0000c7c3d
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 21379188587
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc403d0f30fcc00c4cc03f00f000000c000300ccc
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3f0fccf303c83330fcc33f
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 1091188427
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d4c3e33b3cc59aa9bf112d4c0153b3cc5a800014a2cdc0153b3cb370f8cecf0002aa67c24000b199f09005c0153b1c0000000040000280005080170f8cec731668000528
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4df19952e2c002a6d40004ce9281a62d37c693000000022810000002a65698b000aa4c2e2d37c6930b8b000aa4cc59b19bf11316a466fc446e2c002a931b8b4df1a4c
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3395753016388) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3e333820170054df6a98b4df16d12e2d37c5b45b8b4df16d10000054ce08b8b000a6d16e2c0029b45b8b4df19b5a62c002a6d4b8b4df19b5a62d37c66d698b000a6d1
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc59b19be38f16a466f8e3c59aa9be38f16a2a6f8e3000b19be38c0002a674830001199d20ecdc3e337dab530054df6805c3e337dab530f8cdf68002aa6f8e3
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082714167258) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1892738443701) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e3302a737c6337aa6f0015199d5338000), (unpackWindows 10 3 5 0x2d4c59b801714c59b8b1716c5a98b340028000), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3395753016388) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082714167258) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1892738443701) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 2371188447
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f40310fc403d33303cc0000c000330fcc
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fc8ff20fcc0f2c3f43fdcff4cf2
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 3651188447
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0fc403dc0f4fcc0000c003330031
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff20fcccf20ff73fd03c83f2
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 6211188447
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf4c031003c40ff10c03033cc000003000cc0000031
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c000f0033c03cf0cfc80033303f400f20c3c803f3
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 8771188447
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3f300310fc4f000000c000c00ccc
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff20fcc0f2ccf70fdcff4cf2
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 10051188447
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4fcc00c43313300fc00000c003c00ccc
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf23fc83f3c3f73fdc0f433dccf40f2
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 11331188447
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d00c43f100f4ccc0000c003c00fcc
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc80f30fcc0f2c3f73fd0cc8cf2
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 12611188447
noncomputable def c1861tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc733cc0ff333fcccc3333ccc0000030000fc3033cc
noncomputable def c1861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd33cf4c0fd033f4003d30fc40ff133fc4c03d
noncomputable def c1861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1861tll c1861tlr
noncomputable def c1861trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc803f20cfcb33f2cc3c83cf233ff400f20c3cb3cf2
noncomputable def c1861trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c03f303ccc3f33cfccc0ff3
noncomputable def c1861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1861trl c1861trr
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1861t⟩
theorem c1861tll_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tll.values = true := by
  decide +kernel
theorem c1861tlr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tlr.values = true := by
  decide +kernel
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1861tll c1861tlr (by decide +kernel) c1861tll_closed c1861tlr_closed
theorem c1861trl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trl.values = true := by
  decide +kernel
theorem c1861trr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trr.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1861trl c1861trr (by decide +kernel) c1861trl_closed c1861trr_closed
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 15171188447
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fc83f303cb0fdcff4cf200f40310fc4ccc0000c003f3303d
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 21571188447
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3310fc4ccc3f3003133003c00000c003c00fc0
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf23fc83f3c3f73fdc0f433dccf40f2
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 22851188447
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fc83f303cb0fdcff4cf200f40310fc4ccc0000c003f3303d
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 24131188447
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff20fcccf2cff40f20fcb03d0fc403d3f300003000ccc00c70fd
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 25411188447
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fc83f303cb0fdcff4cf200f40310fc4ccc0000c003f3303d
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 1097588467
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffdc00f700fdc0ff4003103fc433cc0000030000ff30003d
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcccfce00fcc33f333fc8c0ce303c8c3f203fc8c3ce
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 1100788467
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbbde03e5fa757780f97e9017406e6f4400044e92810000002a255ef780f97e92eae0037592ef78007d64d5de001f590002aa27d240000000040000280005087bde001f5900000002281
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbbf4001f34f57d0007cd32ea8003732cbaa000a9460000a89d20defd0007cd3d5240001aaaefd0000a1e0174054687800001513827ea80000e0afaa00003827bf4000287b57d0000a36
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801951946729) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xa8800d0014a89c0038000), (unpackWindows 11 3 5 0x1abeaefd3dfa01745d5cbaa6aefbbdef7bc0028000), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801951946729) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 1110388467
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf383f3cc380f2c03b0ce0fc4fcc00c4f000000c00333003d
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 1113588467
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130c4ccc3f03fc03f33f003303c000000c003c03cc0
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce0fcc0cec03b30ec33833d3cf403d3cc43f130f40f2
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 1119988467
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c43f100f4ccc0000c003c00fcc
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccf0ce0fcb00ecc3b3ce
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 1129588467
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf303d003c8c0fe000c40ff10000030000cf30003d
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 1142388467
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ccc3f30cc00000c003c00fc0
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0fecffb03e00f433d03cb33e
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 1145588467
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc403d0fc4cf1f3c4ff1ff33ccc3f33c0c0000c003330031
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cc3f3fffb3fe3ff8cf3c3f83f2c0fb0323ff7ffd03c83fe
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 1151988467
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf0fe0fcb03ecff83fd0fc403d3f300003000ccc00c40f2
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 2371188487
noncomputable def c1876tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a254b6a000a94400000008a0400044e9281a3de0002c90002aa27b240000000040000280005087bde0002c92d478000b34
noncomputable def c1876tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d4900006aba3ec000120c0002a27483016c054687c00001513827bde0025f668f780097d9b51e0025f65efb0000483
noncomputable def c1876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 784368457673) c1876tl c1876tr
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2a200295138000), (unpackWindows 7 3 5 0x2d8b6a5a8fa3def7bc0028000), c1876t⟩
theorem c1876tl_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tl.values = true := by
  decide +kernel
theorem c1876tr_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876tr.values = true := by
  decide +kernel
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 2) c1876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 784368457673) c1876tl c1876tr (by decide +kernel) c1876tl_closed c1876tr_closed
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 3651188487
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffdc00f700fdc0ff4003103fc433cc0000030000ff30003d
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c0ff30ffccc0cf33fc803f3303c8c3f203fc833f3
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 8771188487
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0f20fcf30f0fc4fcc00c4f000000c00333003d
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 11331188487
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c43f100f4ccc0000c003c00fcc
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc3c0cfc33c3f33cc80f203cf00f
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 12611188487
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c43f100f4ccc0000c003c00fcc
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f30fc8c333ccf00f
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 15171188487
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f10cf3000310c3c4f00c000003000cc033f00c
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303ffc03300fcc00f2fc3c40ff1000f4c033
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 21571188487
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ccc3f30cc00000c003c00fc0
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fc3f300f433d03cb03f
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 24131188487
noncomputable def c1883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc3f30fc8ff2c0fc0f20fc403d3f300003000ccc00c4cf2
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1883t⟩
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  decide +kernel
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 25411188487
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fc3f30fc8cf33fcc3fd0fc403d3f300003000ccc00c40f2
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 1129588567
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c4031f0c7cf13f30cccf333c000000c00f033fcc
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0fcc0fe3cfbf3e33f8c3ef0fbc3d00f4c3d03c833e
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
