import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1586M : Machine 4 := unpackMachine4 11756165587
noncomputable def c1586tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc43fc3ff3ffc03f0cfc00000c00f03cfc
noncomputable def c1586tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8cf2f3c83f23ccbf3230cbc320cc80f2
noncomputable def c1586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1586tll c1586tlr
noncomputable def c1586trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe000fcfe0ff8ffefcf80fe30fbc3e3cf8cfe
noncomputable def c1586trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0f0c00f303cf0f
noncomputable def c1586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1586trl c1586trr
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1586t⟩
theorem c1586tll_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tll.values = true := by
  decide +kernel
theorem c1586tlr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tlr.values = true := by
  decide +kernel
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1586tll c1586tlr (by decide +kernel) c1586tll_closed c1586tlr_closed
theorem c1586trl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586trl.values = true := by
  decide +kernel
theorem c1586trr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586trr.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1586trl c1586trr (by decide +kernel) c1586trl_closed c1586trr_closed
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 20716165587
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3233c8331fff003130cbcfc0ff00fc00003c033f0ffc
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 23276165587
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f20cc4c32f0cbcfc0ff00fc00003c033f0031
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30fffcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 1519365587
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c3cff0c80fe0f0c03130c40fc000300033f0c32
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 2799365587
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cc0fc3f83c3cf0f03130cb0fc00000fc00c40fe
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 5359365587
noncomputable def c1591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff33fc3ff00fc00000c0c3030fc
noncomputable def c1591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c80320cc73313cc4c32
noncomputable def c1591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1591tll c1591tlr
noncomputable def c1591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c00c3c3cf0f3fe03fb0fe0ff8003
noncomputable def c1591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c1591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1591trl c1591trr
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1591t⟩
theorem c1591tll_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tll.values = true := by
  decide +kernel
theorem c1591tlr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tlr.values = true := by
  decide +kernel
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1591tll c1591tlr (by decide +kernel) c1591tll_closed c1591tlr_closed
theorem c1591trl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591trl.values = true := by
  decide +kernel
theorem c1591trr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591trr.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1591trl c1591trr (by decide +kernel) c1591trl_closed c1591trr_closed
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 11759365587
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c803230c83320ff003100000c003f0331
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf0f0c00f03f83fe000cc0f
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 16879365587
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ff3f83c3f0fc0fe30cbc32f3f000003f0cfc00c4cfe
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 20719365587
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c300c400003f0c32
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 23279365587
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c300c400003f0c32
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 24559365587
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fcc3200000fc00c40fe
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 2818573587
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c83c300c400003f000d
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 2818581587
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c83c300c400003f000d
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 2818597587
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0030f0c00d00000fc00c4c32
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 2818613587
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c83c300c400003f000d
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 2818621587
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c83c300c400003f000d
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 2818629587
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0cc400d0c343fc00000c003f0031
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc83c3033cf3200c8c320cc8cf2
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 2818637587
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0030f0c00d00000fc00c4c32
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 2818653587
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc320f0c0310000c0003f003d
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 2818661587
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f40fd30c7c3100f7cfc00c70fc00000fc33f3031
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3cfc3ff0c3c330cbc32cf0c0cf
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 2818669587
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c83c300c400003f003d
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 2818677587
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cf0f0f003300f3c330cb03100f70fc00000fc00c4003
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 2818693587
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c3c3033ccf20ff4c323fc803d00c433103f000003003c00ff00fd
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 2818709587
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f433100f43fc00003c003f0031
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c3f230c80f233c8ff2
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 2818717587
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030c3c3003c03d00000fc00c4c32
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 4104965587
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00383c300c400003f0c32
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 4140165587
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f83c300c400003f0c32
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 4143365587
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f0c0cf0f0f003300f3c300fb03130cb0fc00000fc00c4003
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 14338565587
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c303f000030f0031
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 15618573587
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3334031c0c4c3103f30fc0003000c0f0cfc
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffcf0cfc3f0c8cc30f0f03f
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 15618581587
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0f0f3c33f0f03130370fc00000fc00c4c32
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 15618597587
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0030f0cfc330cb03130370fc00000fc00c4003
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 15618621587
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0c00d00000fc00c4c0d
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 15618653587
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0c0310003c0003f0c3d
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 15618661587
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f7cfc00000fc33f0031
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3c3f3f4c32f0c80ff
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 15618677587
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fffc303ff3c3f00c3c33f0c00330f4c3200c400003f30fcc0c7003
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 15618693587
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c400003f0c3d
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 15618717587
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c400003f0c3d
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 16904965587
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0f0f3c33f0f03130cb0fc00000fc00c4c0e
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 22028165587
noncomputable def c1625tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x3ae33281000000016fea12fbbe000eb8e4ef7be000eb8e4f77be000eb8e40000000002281017cc000eb8e4f77d400007b50003be00007b502f99400007b500000000000100000000000b894ef7d400007b500001d000eb8e4
noncomputable def c1625tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x50000058a2f99400000a1eefa94000003820001d000f6cf9f329400000382077d400000382017dd01d6fee9f77bd01d6fee92fbbd01d6fee92fbbe000f6cd1ef7be000f6cd1f77be000f6cd1ef7bd01d6fee9000be01d6fee9
noncomputable def c1625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 26164941778129) c1625tll c1625tlr
noncomputable def c1625trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x501d71f4e2f999000075da017dd000ebf3ef77bd000ebf3e2fbbd000ebf3e000be000eb6460001d0000bf3ef77be00007a2e2fbbe00007a2e017cc00007a2ef77d400000a1e003be00000a2eef7be00007a2eef7bd000ebf3e
noncomputable def c1625trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x2fbbd01d71d7b017dd01d71d7bef7bd01d71d7b017da000eb7c70000001d719f7f77bd01d71d7bf77ba000eb7c7000080000b7c7ef7ba000eb7c70000000171403ef7d9000075daf77d9000075da000be01d71d332fbba000eb7c7
noncomputable def c1625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4093103863258) c1625trl c1625trr
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4213139579079198) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x1d71000eb0000b0000700000), (unpackWindows 16 4 5 0x2fbbef77beef7be003be000be017dd2fbbdf77bdef7bd0001df77d4ef7d42f994017cc0000500000), c1625t⟩
theorem c1625tll_closed : every (GhostNGram.checkLocal c1625M c1625S 3) c1625tll.values = true := by
  decide +kernel
theorem c1625tlr_closed : every (GhostNGram.checkLocal c1625M c1625S 3) c1625tlr.values = true := by
  decide +kernel
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 3) c1625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 26164941778129) c1625tll c1625tlr (by decide +kernel) c1625tll_closed c1625tlr_closed
theorem c1625trl_closed : every (GhostNGram.checkLocal c1625M c1625S 3) c1625trl.values = true := by
  decide +kernel
theorem c1625trr_closed : every (GhostNGram.checkLocal c1625M c1625S 3) c1625trr.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 3) c1625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4093103863258) c1625trl c1625trr (by decide +kernel) c1625trl_closed c1625trr_closed
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 3) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4213139579079198) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 3266581587
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0334c320fcc03100000fc33f000d
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 3266597587
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30c83f3003c03100000fc33f00cd
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 3266661587
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7031f0c4c3d33f3cfc00000fcc3f0031
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff330cbc320fcfff3
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 3266677587
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4031c0c4cfc00000fcc3f3cfc
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cff330c83f3cfccc0f
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 5826581587
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00cc3f3003c03100340fc0000c0033f0c32
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 5826661587
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0fcfc3200cc00f00f403130c40fc0000c0033f0c32
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 16066581587
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c7031c034cfc00000fcc3f3cfc
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff330c83f3cfcfff3
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 16066597587
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33703130c4ccd33f3cfc00000fcc3f0031
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff3fcfff3f0c83f3cfcf03f
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 16066661587
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cbcfd30c83f3f0f4031f0c4cfc00000fcf3f0cfd
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 16066677587
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff0fccc32f0cbc3f33f4031f0c4cfc00000fcf3f3cfd
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 17356165587
noncomputable def c1636tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3cfc0ff33fc03f30fc00000c0c300cfc
noncomputable def c1636tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2fcc403230cb33100c70310cc4f31
noncomputable def c1636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1636tll c1636tlr
noncomputable def c1636trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf38ccef3383cec0380ce3fcbff2003b0ce
noncomputable def c1636trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3ff383f3cfcfff3
noncomputable def c1636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1636trl c1636trr
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636tll_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tll.values = true := by
  decide +kernel
theorem c1636tlr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tlr.values = true := by
  decide +kernel
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1636tll c1636tlr (by decide +kernel) c1636tll_closed c1636tlr_closed
theorem c1636trl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636trl.values = true := by
  decide +kernel
theorem c1636trr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636trr.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1636trl c1636trr (by decide +kernel) c1636trl_closed c1636trr_closed
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 17359365587
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce00c703130c8cfc00000fcc3f3cfc
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffff30fcf3f33fcf03f
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 17391365587
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe0fcc3fff0c803130c8cfc00000fcf3f0cfe
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 18626581587
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d30c8031c0c4c0dc3f0cfc0003c0003f3cfc
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffffcfc3f0fcf3f33fcccff
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 18626661587
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c7c3130f4cfc0003c0003f3cfc
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0cbc330fcccff
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 5890573587
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323337ccdf0c703130c7c0df3f30fc33f303c000300003f0031
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cfffcf3f33fcfcf300cccf30fcc00f
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 18690573587
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d333403130c7c3103f0cfc0003000c0f3cfc
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff3cc3f3f0cbc3333cfc3f
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 22530573587
noncomputable def c1643tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0fc3c3f3f0fcf00f000fc00003c000300f0c0fc
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3430cd3c337f0cdfc0c4f00df0ff000313c0c7f00d
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1643tll c1643tlr
noncomputable def c1643trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff0320c3ccf0f33ff37ffcdfcf340fcd0ff343032
noncomputable def c1643trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffffff30cffcf3ff03fcc3ff30cfccf3f3fcfccfff3
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1643t⟩
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tll.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlr.values = true := by
  decide +kernel
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trl.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trr.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 770581587
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3f334c32cfcf031c0370fc00000fc00c4ccd
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 773789587
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f330cb00ecfcf03133370fc00000fc00c7ccd
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 776989587
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f330cb00ecfcf03133370fc00000fc00c7ccd
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 789789587
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f340310cc400d03000fc0000c003c003fc
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf30ec33b3ce33c8ff230c83323ccb00e
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 796189587
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f330cb00e00c400003f0ccd
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 812189587
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f330cb03ecfcf03133370fc00000fc00c7ccd
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 821789587
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340310cc430d3f000fc0000cc00f003fc
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0fb0fecff83f230c80f233c8ff2
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 824989587
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330cb03ef0f8cf100000fc00c4ccd
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 828189587
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe0fcf03e33c8ff2c3f8ccd3f343fc00000fc00c4c32
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 831389587
noncomputable def c1653tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc003f03c00000cc0f300fc0
noncomputable def c1653tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d0cc7c0d0c37f0d
noncomputable def c1653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1653tll c1653tlr
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f33fcccf3c3fb3fef3ccff20fcb3f2c3cb03230c80f233cb03e
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1653t⟩
theorem c1653tll_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tll.values = true := by
  decide +kernel
theorem c1653tlr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tlr.values = true := by
  decide +kernel
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1653tll c1653tlr (by decide +kernel) c1653tll_closed c1653tlr_closed
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 2050597587
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f330c83f33fcf03133370fc00000fc00c7ccd
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 3330597587
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c03f3f330c83f33fcf03133370fc00000fc00c7ccd
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 5890597587
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3230c4ccdf337cfc00c70fc00000fc33f3031
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c00fc03cff30fcf3f3ffcc0cf
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 8450597587
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3343f31000340c31000c430310f0c43cfc0c3f00cfc03c0000000c0003c00003f03ffc
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3ccf0f00f3cc00f030cc03f33303cfff23fcc8f3f23f0c830323c0c83c320fcc80033
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 9730597587
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f34c310cc4f310ff0ffc00000fc33f0031
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf3fcbff2f0c8cf2f3c83f3
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 11010597587
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f30c83f300c400003f0ccd
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 14850597587
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034ccdc0c4c310034cfcf3f00fc0000c00c3f0031
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc0fc3ffcfff3f33fcc03330cbc320fcfff3
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 16130597587
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33703130c4ccd33f3cfc00000fcc3f0031
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff3fcfff3f0c83f3cfcf03f
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 17410597587
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3c0ff3f330c83f33fcf03133370fc00000fc00c7ccd
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 18690597587
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3230cfccdf0c4ccd30cbcfc00c70fc00000fc33f3031
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfff03ff0fcff30fcf3f3ffcccff
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 21250597587
noncomputable def c1664tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fc03f30fc33f33c03f03cc00000cc00f03fc0
noncomputable def c1664tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730d3cc7f313034c310cc40313ff3ffcc0c7331
noncomputable def c1664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1664tll c1664tlr
noncomputable def c1664trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcb03333cbcf23fcbfcd30cbccdfc34ccd3f37c32
noncomputable def c1664trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff3fcfff3c3cc3f3cfcf03f
noncomputable def c1664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1664trl c1664trr
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1664t⟩
theorem c1664tll_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tll.values = true := by
  decide +kernel
theorem c1664tlr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tlr.values = true := by
  decide +kernel
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1664tll c1664tlr (by decide +kernel) c1664tll_closed c1664tlr_closed
theorem c1664trl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664trl.values = true := by
  decide +kernel
theorem c1664trr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664trr.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1664trl c1664trr (by decide +kernel) c1664trl_closed c1664trr_closed
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 23810597587
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f333c8ff2c0fcccd3f343fc00000fc00c4c32
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 25090597587
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff34c32f337c0d3334fcdc0c7cfc00c70fc00000fc33f0c31
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc0ff0ffcfff3f33fcfcf3c0cccf30fcfff3
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 777029587
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c403100000fcc3f3031
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf30e30c8c0e0c38f0e
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 5890637587
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c30f033c3f300cc0f3003cc323034ccd00c400003f0cfc30c7c32
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 14850637587
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d333403130c4f3103f0cfc0000cc03f00ffc
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0330fcc33ffccbcf230cbc323ccbff2
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 18690637587
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3334c32f3f003100000fc33f3c31
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc33f33cc3f330fccff
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 5890653587
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8033f3f4c3133f4c3200c4cfcf3f00fc0003c3cc3f3031
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033fff3cfccff3003f0cf
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 18690653587
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c7c3133f4cfc0003c3c03f3cfc
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 2050661587
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c7c31f0f4cfc00000fcc3f3cfc
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cff330cbc320fcfff3
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 3330661587
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdf0c4c3df0f7cfc00c70fc00000fc33f3031
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fff30f3f3cf0fcf3f3f3f4c32f0c8ff3
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 5890661587
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd30cbc3d30c7c3133f7cfc00c70fc00000fc33f3031
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 14850661587
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fccc32f0c83fff0f4031f0c4cfc00000fcf3f0cfd
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 16130661587
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cbcfd30c83f3f0f4031f0c4cfc00000fcf3f0cfd
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 18690661587
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c7c3d33f7cfc00000fc33f0031
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 21250661587
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc7c3dfff0031f0c7cfc0ff00fc00003c033f0ffc
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcff20fcc3ff30cbc32f3f4ffdfff4cf2
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 22530661587
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f433fdfc0f430fd3c3f40031fc0c4f0fc0000000fcfc3f0f03d
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffff03200fcc33ff3fff7fffdfcff40ffd0fff43032
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 25090661587
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c31f0f7cfc00000fc33f0031
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc323ff7ffd30c83f3
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 777069587
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f330cbc0ecfcf03133f70fc00000fc00c7cfd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 796269587
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfd3ff40320ff003100000c003f0331
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff0ef33bfce303bc0e33c8ff20038f0e
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 825069587
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f330cbc3e00c400003f0cfd
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 828269587
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cc4cfd3ff43fc00003c003f0031
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe0fc8ff2f0fbcfe
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 2050677587
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403130c7c31c3f0cfc000300003f3cfc
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03c3cf3f3cff330cbc320fcfff3
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 3330677587
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3f03f3f330c83f33fcf03133f70fc00000fc00c7cfd
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 5890677587
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3200cfcfd30c4cfd30cbcfc00c70fc00000fc33f3031
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3c00ff03cff30fcf3f3ffcc0cf
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 8450677587
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf3cc83f3f03c03133f4c3c000030003f0c32
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 9730677587
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f4f3df0f433dfcf433100c7c31f3f000003f0cfc0ff0c3d
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03cff3ffcfccff3cfc3333cccf230cbc323fc83f3
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 14850677587
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c7c3130f4cfc0003c0003f3cfc
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f330cbc32f0cfc3f
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 16130677587
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff0fccc32f0cbc3f33f4031f0c4cfc00000fcf3f3cfd
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 18690677587
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbc3133f7cfc00000fc33f0031
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 21250677587
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00310cc4cfc00003c003f03fc
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffc3f330c8cf23fcbc3f
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 22530677587
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f30c83f300c400003f0cfd
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 25090677587
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcffd30c803100000fc33f43f3
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 773901587
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c43f1f0f70fc000303c03f33fc
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f38cf30fccc320ff4ffdfff4cce
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 777101587
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdffc73f13fc703df3c703133c70fc00000fc00c43f1
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccfceff3b3f33338c32f038ffd0ff73fdfff7cce
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 780301587
noncomputable def c1699tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fc00ff303fc30ff000fc0000000c0c030300fc
noncomputable def c1699tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff103fc70ff133fc4c331c00c40331c0cc7c331
noncomputable def c1699tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1699tlll c1699tllr
noncomputable def c1699tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fd00ff703fd30ff430fdcffc4fff1fffc730fd
noncomputable def c1699tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffd33ff7cffd0fff40ffdccff4f3fdfcff70ffd
noncomputable def c1699tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1699tlrl c1699tlrr
noncomputable def c1699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1699tll c1699tlr
noncomputable def c1699trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ce0003b000e0033830f2ffff400320c0cb30f2
noncomputable def c1699trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce0cf3b33ce3cf38c3cef033803cec0f3bc3ce
noncomputable def c1699trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1699trll c1699trlr
noncomputable def c1699trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f33ff3bffce00fcc3fcec3f38cfcef3f3b3fce
noncomputable def c1699trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f0fcc0ff3c3fcfcff3
noncomputable def c1699trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1699trrl c1699trrr
noncomputable def c1699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1699trl c1699trr
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1699t⟩
theorem c1699tlll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlll.values = true := by
  decide +kernel
theorem c1699tllr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tllr.values = true := by
  decide +kernel
theorem c1699tll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1699tlll c1699tllr (by decide +kernel) c1699tlll_closed c1699tllr_closed
theorem c1699tlrl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlrl.values = true := by
  decide +kernel
theorem c1699tlrr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlrr.values = true := by
  decide +kernel
theorem c1699tlr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1699tlrl c1699tlrr (by decide +kernel) c1699tlrl_closed c1699tlrr_closed
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1699tll c1699tlr (by decide +kernel) c1699tll_closed c1699tlr_closed
theorem c1699trll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trll.values = true := by
  decide +kernel
theorem c1699trlr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trlr.values = true := by
  decide +kernel
theorem c1699trl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1699trll c1699trlr (by decide +kernel) c1699trll_closed c1699trlr_closed
theorem c1699trrl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trrl.values = true := by
  decide +kernel
theorem c1699trrr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trrr.values = true := by
  decide +kernel
theorem c1699trr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1699trrl c1699trrr (by decide +kernel) c1699trrl_closed c1699trrr_closed
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1699trl c1699trr (by decide +kernel) c1699trl_closed c1699trr_closed
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 809101587
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f330c8ffdfff4cfef3f7c3d33f403100000fc0fc43fd
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 5890717587
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f3f0c8033003cc3133f4cfc00000fc00c4c32
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 18690717587
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbc3133f7cfc00000fc33f0031
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 8517765587
noncomputable def c1703tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf00fc0cf333c3cf30c0cf003000003000cc0303c
noncomputable def c1703tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3130c8c31f0c4f313ff3ffc33f3cfccff0031
noncomputable def c1703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1703tll c1703tlr
noncomputable def c1703trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfcefc38ccef338c0ef03bcf23ccbf32ffc8f0e
noncomputable def c1703trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3fcfff333cfcf30fcc0cf
noncomputable def c1703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1703trl c1703trr
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1703t⟩
theorem c1703tll_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tll.values = true := by
  decide +kernel
theorem c1703tlr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tlr.values = true := by
  decide +kernel
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1703tll c1703tlr (by decide +kernel) c1703tll_closed c1703tlr_closed
theorem c1703trl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703trl.values = true := by
  decide +kernel
theorem c1703trr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703trr.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1703trl c1703trr (by decide +kernel) c1703trl_closed c1703trr_closed
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 11077765587
noncomputable def c1704tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f0cfcc0f333c03f30c00f03300000300003033c0
noncomputable def c1704tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3130cbc310cc4f31fff00310ff33fc3ff0c31
noncomputable def c1704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1704tll c1704tlr
noncomputable def c1704trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc3bff2f03830e33cbcf20cc8f32fcc8ff2
noncomputable def c1704trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cff3ffcc3cf33cfcf3f338fceff383f3
noncomputable def c1704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1704trl c1704trr
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1704t⟩
theorem c1704tll_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tll.values = true := by
  decide +kernel
theorem c1704tlr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tlr.values = true := by
  decide +kernel
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1704tll c1704tlr (by decide +kernel) c1704tll_closed c1704tlr_closed
theorem c1704trl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704trl.values = true := by
  decide +kernel
theorem c1704trr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704trr.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1704trl c1704trr (by decide +kernel) c1704trl_closed c1704trr_closed
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 21317765587
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc4c31f0c7ffccff0ffc00c7cfcc3f0cfcc0f0000c0003c003f03fc
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcff3f3cc3f3ffcffcef338fcef03bc3233c8ff23338cf3
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 23877765587
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c833130c8c31cff0031f0c7cfcc3f0cfcc0f0000c0003c003f03fc
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcff3f3cc3f3ffcffce0f38fce33383f23fcbc0ef338cf3
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 840973587
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3333bccecfcf031c0370fc00000fc00c4c32
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 840981587
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3333bccecfcf031c0370fc00000fc00c4c32
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 840997587
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcfcce00cf3f330cb031c0370fc00000fc00c4cce
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 841013587
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c034c3233380310000c0003f000d
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 841029587
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f330c8cce00c400003f300d
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 841053587
noncomputable def c1712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f338c3233383f300f4031c0c40fc0000c00c3f303d
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1712t⟩
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  decide +kernel
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 841069587
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f3333bccecfcf031c0f70fc00000fc00c4c32
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 841093587
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc703d3f000fc00000c033003fc
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fc8cce3f38f32c3f73fd30c8cf2
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 841101587
noncomputable def c1715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfccef038cce0fcf03d33c7cf100c400003f30fcc0c4c32
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1715t⟩
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  decide +kernel
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 841109587
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0fccff230c8cf2333b03dc3f43fc00000fc00c73fd
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 841117587
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3f338cf30fcfc0ec0f4c3200c400003f30fcc0c4cce
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 2124165587
noncomputable def c1718tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff00fc00000c0c3030fc
noncomputable def c1718tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200c8c3233c8f31c0c4331ccc7f31
noncomputable def c1718tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1718tll c1718tlr
noncomputable def c1718trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f380ceffc800ec03b0ce
noncomputable def c1718trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cff3ff383f3cfcfff3
noncomputable def c1718tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1718trl c1718trr
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1718t⟩
theorem c1718tll_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tll.values = true := by
  decide +kernel
theorem c1718tlr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tlr.values = true := by
  decide +kernel
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1718tll c1718tlr (by decide +kernel) c1718tll_closed c1718tlr_closed
theorem c1718trl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718trl.values = true := by
  decide +kernel
theorem c1718trr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718trr.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1718trl c1718trr (by decide +kernel) c1718trl_closed c1718trr_closed
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 4684165587
noncomputable def c1719tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffc0ff33fc3ff00fc00000c0c3030fc
noncomputable def c1719tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf200c8c3233c8f31c0c4331ccc7f31
noncomputable def c1719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1719tll c1719tlr
noncomputable def c1719trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f380ceffc800ec03b0ce
noncomputable def c1719trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cff3ff383f3cfcfff3
noncomputable def c1719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1719trl c1719trr
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1719t⟩
theorem c1719tll_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tll.values = true := by
  decide +kernel
theorem c1719tlr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tlr.values = true := by
  decide +kernel
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1719tll c1719tlr (by decide +kernel) c1719tll_closed c1719tlr_closed
theorem c1719trl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719trl.values = true := by
  decide +kernel
theorem c1719trr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719trr.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1719trl c1719trr (by decide +kernel) c1719trl_closed c1719trr_closed
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 5964165587
noncomputable def c1720tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1720tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8cf2f3c8ff2fcc40320cc73313cc4c32
noncomputable def c1720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1720tll c1720tlr
noncomputable def c1720trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3ce3f3bfce333bccec0380cec3383ce
noncomputable def c1720trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cfcfccff3ffcf0cf
noncomputable def c1720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1720trl c1720trr
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1720t⟩
theorem c1720tll_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tll.values = true := by
  decide +kernel
theorem c1720tlr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tlr.values = true := by
  decide +kernel
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1720tll c1720tlr (by decide +kernel) c1720tll_closed c1720tlr_closed
theorem c1720trl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720trl.values = true := by
  decide +kernel
theorem c1720trr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720trr.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1720trl c1720trr (by decide +kernel) c1720trl_closed c1720trr_closed
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 8524165587
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f31c00c80c310fff000310ccc400fc033f0c0c0000000f0033f0033fc
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303f3c30ce30038cf0e0f338f3f2c3fc8fcf20fcc8f0f2c0fc8fff2
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 9804165587
noncomputable def c1722tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdd803adf5000000022814dd803adf5009600eb7d4641803adf5217600eb7d4bb20001e5012c800079408320001e5000002dfb79400000000400000000b7940258001e50000480eb7d4
noncomputable def c1722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x96000082e6418001e0ba0c8000081e64200000e08002800058abb20000207a17600f2ac1bdd803cab0590600f2ac1001203caac409600f2ac14dd803cab052c80000382
noncomputable def c1722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48202369) c1722tll c1722tlr
noncomputable def c1722trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x832a001d72aeca80075ca026a001d72af7b80eb63e0012b7ed8f92ca80075ca4dee03ad8f809b80eb63e642e03ad8f8004800b63e85d8001e0baf76000782e4b2003ad8fa17b80eb63e
noncomputable def c1722trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x217b9d6fbb3bdee75beecd90b9d6fbb3bb2075beecc09b9d6fbb34dee75beecc0049d6fbb34b2075beecc0003f6f483025875be1b8000016f483000075bf09e0c81d6fbb3
noncomputable def c1722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 701955554) c1722trl c1722trr
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337345472558) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x16fd9d6f01d6002c0038000), (unpackWindows 15 3 5 0x17bde17ba6f7642e04deec841904b217bb217626ec641804b00048000), c1722t⟩
theorem c1722tll_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tll.values = true := by
  decide +kernel
theorem c1722tlr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tlr.values = true := by
  decide +kernel
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48202369) c1722tll c1722tlr (by decide +kernel) c1722tll_closed c1722tlr_closed
theorem c1722trl_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trl.values = true := by
  decide +kernel
theorem c1722trr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722trr.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 701955554) c1722trl c1722trr (by decide +kernel) c1722trl_closed c1722trr_closed
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337345472558) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
