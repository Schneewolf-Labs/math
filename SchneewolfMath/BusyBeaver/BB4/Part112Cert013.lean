import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c1608M : Machine 4 := unpackMachine4 17677489217
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304ff00fc33f003040f0c3c333000c03303cc0cf0
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3c08cc23f083cdcf340cdcf04fc1c334c02
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333cf38fce00cf0ce3338f0e0c3b30e03383ce
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc3f303cf0f3cfcc33f
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 17677569217
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc020ff73fdcf070c10f04fc13fc03f0cfc30f000c00f033c00c1
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03300fc0ff3f383cecf3b0ce30380ce3338033
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 17677761237
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00030c02
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 17677761257
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f300800e03380c10f0400c00c00f00004002
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 17677761277
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0200380ce03043c100c00f00030002
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 17677761297
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00030c02
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 17677761337
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00030c02
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 17677761357
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f300800e03380c10f0400c00c00f00004002
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 17677761377
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0200380ce03043c100c00f00030002
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 17677761397
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00030c02
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 17677761477
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f000f0c02
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 17677761497
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04cfcf3f00c130f3c3c00c00f000f00fc
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cc03f30fc033f00800e0338c33
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 17677761537
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f000f0c02
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 17677761557
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f000f0c02
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 17677929217
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0400d00c00f00304c02
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 17677969217
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0400d00c00f00304c02
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 17677993217
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0400d00c00f00304c02
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 17678049217
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0403d00c00f00304c02
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 17678081217
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00f00304c02
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 17678241217
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00f00304c02
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 17678577217
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c103c30f000c0c30f0c0001
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc00e033b0ce3334032c0340cdc334c32
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 17678585217
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070f000c3c3003c00c1
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cf00e3334c3200380ce
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 17678593217
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070f000c3c3003c00c1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc03300fc0ce3334c32003b0ce
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 17678625217
noncomputable def c1631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb3cd3f34c323f04ccdc3043c1cf043cd
noncomputable def c1631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1631tll c1631tlr
noncomputable def c1631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3b0ce33383ce0c3b30e3cc800e30380ce
noncomputable def c1631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fcc03f00cf03303cf03f
noncomputable def c1631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1631trl c1631trr
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1631t⟩
theorem c1631tll_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tll.values = true := by
  decide +kernel
theorem c1631tlr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tlr.values = true := by
  decide +kernel
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1631tll c1631tlr (by decide +kernel) c1631tll_closed c1631tlr_closed
theorem c1631trl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631trl.values = true := by
  decide +kernel
theorem c1631trr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631trr.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1631trl c1631trr (by decide +kernel) c1631trl_closed c1631trr_closed
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 17678657217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1c3043c1cf070f0f007c3000c0c3003c00c1
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00380cec33bcfdc0cb0fdf0f40fd33f4c32
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 17678665217
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd3f043c1cf07fc10304cf0f3c00f000c3c30c3c30c1
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f00ccccef33b033033800ef03bffdcff4ffd30cb0ce
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 17678673217
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc3f033bc320038033f3f43c133f40f000c3c300304c32
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 17678697217
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xecff4c3233f73c13f043fdc304cf003040f000c3c30c3c03c1
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc03fc0ff0ff00cf3ce3f38cce033b0ce0f3b033
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 17678713217
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43c1cf04fc1c3c00c100c3c3003c30c1
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03f0ffccce00380cec338033
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 17678721217
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f04c0100c00f0c3c3c01
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00eff0703230c80ce
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 17678881217
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f04c3200c00f00307c32
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 17679041237
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c30700c00c00f0c3c0ccc
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033f0cc0ce3f04c32003b0ce
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 17679041277
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04ccc00c00f0c3c00c1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033f0cc0ce30c800ec03b0ce
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 17679041297
noncomputable def c1641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f04ccc00c00f0c3c00c1
noncomputable def c1641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3300ff0ce30c800e0338033
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1641t⟩
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  decide +kernel
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 17679041337
noncomputable def c1642tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x218962aa0008624faa800209962aa00083e58aa800080026aa0008264faa8000000006020ab800991cbb6e00264700083e4faa8
noncomputable def c1642tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2edbbe5893482ae99624d2edba65893482aef9624d20abe24f934bb6e993e4d20abbe4f934bb6ef93e4d2edbe24f934
noncomputable def c1642tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245100108084) c1642tlll c1642tllr
noncomputable def c1642tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ddb2c4b171b76c9f2c5c04152c4b171576cb12c5c6dda04cb17010549f2c5cbb6f89624d01050132c5c55da04cb171576c9f2c5c
noncomputable def c1642tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20aba64f6ca0008000143a0ab80096cabb6e0025b2a0ab8000382000004d604400049f584100012c56106edb8000382
noncomputable def c1642tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1642tlrl c1642tlrr
noncomputable def c1642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245163059508) c1642tll c1642tlr
noncomputable def c1642trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb6f8961b2a0abbe586cabb6ef961b2a0abe2586cabb6f893db2a0aba6586ca82aef93db2aedbbe4f6ca82af893db2aedba6586ca
noncomputable def c1642trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4500004830021896155957380004836dce000120c00826585560020993d5580083e4f5560021893d5580083e58556
noncomputable def c1642trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2147521878) c1642trll c1642trlr
noncomputable def c1642trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x55db2c4aefd576c9f2bbf6ddb27caefc1054b12bbf55da04caefdb768132bbf55da0002e9db768000ba7041404caefc10549f2bbf
noncomputable def c1642trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b76cb127e36ddb27c9f8c1054b127e355db2c49f8c10549f27e3041404c9f8d57681327e36dda04c9f8d576c9f27e3
noncomputable def c1642trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887314193343) c1642trrl c1642trrr
noncomputable def c1642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70061656999) c1642trl c1642trr
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3220057683658) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18961f2c2658962527c8099624f7c9e993c0048000), (unpackWindows 8 3 5 0xbb6f055c00836ed55da08280020000), c1642t⟩
theorem c1642tlll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlll.values = true := by
  decide +kernel
theorem c1642tllr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tllr.values = true := by
  decide +kernel
theorem c1642tll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245100108084) c1642tlll c1642tllr (by decide +kernel) c1642tlll_closed c1642tllr_closed
theorem c1642tlrl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlrl.values = true := by
  decide +kernel
theorem c1642tlrr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlrr.values = true := by
  decide +kernel
theorem c1642tlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1642tlrl c1642tlrr (by decide +kernel) c1642tlrl_closed c1642tlrr_closed
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245163059508) c1642tll c1642tlr (by decide +kernel) c1642tll_closed c1642tlr_closed
theorem c1642trll_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trll.values = true := by
  decide +kernel
theorem c1642trlr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trlr.values = true := by
  decide +kernel
theorem c1642trl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2147521878) c1642trll c1642trlr (by decide +kernel) c1642trll_closed c1642trlr_closed
theorem c1642trrl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trrl.values = true := by
  decide +kernel
theorem c1642trrr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trrr.values = true := by
  decide +kernel
theorem c1642trr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887314193343) c1642trrl c1642trrr (by decide +kernel) c1642trrl_closed c1642trrr_closed
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70061656999) c1642trl c1642trr (by decide +kernel) c1642trl_closed c1642trr_closed
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3220057683658) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 17679041397
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20f04c32f0cbccc00c00f033300c1
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffc3300380ce00cc03f
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 17679041497
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc3f00cc00e033bc3330c80c10f04cfc00c00f0f3f3c32
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 17679041597
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c83c1cf04fc133f00c100c00f0c3c30c1
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03f0ffc033033b0ce333bc33
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 17679361237
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc3200380ce03300c100c00f000303c1
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 17679361277
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00330c32
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 17679361297
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f00330c32
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 17679361377
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33203cc800c100f0430320033003cc000c000f0033c00fcc
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0033000fc033f0003800ce0f3c833f20ffc80cce
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 17679361397
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f20f3c800c100f0430320033003cc000c000f0033c00fcc
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f33000fc033f0333800330ffc8000e003380333
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 17679361497
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f033bc3200380330f07cfc03040fc00c00f033f0c32
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 17679361557
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f003f0c32
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 17679361577
noncomputable def c1653tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x455f77dcc54d97ddf7300451f77dcc54d87ddf7319361f77dcc00007dddf015360007dcc000000006000005f7779000080026aa19360007dcc
noncomputable def c1653tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22a603eeec8002000050e002003eeea80026efbbaa000004d60466c980003820414001f79000000032010001bbbc8060ac8000382
noncomputable def c1653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732582538700) c1653tll c1653tlr
noncomputable def c1653trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22a77ddd9ba6c9800766e22a67ddd9ba6c99f7766e00097ddd4f8008000955622a7bbeeeca6c9eefbbb200087ddd4f88a9800766e
noncomputable def c1653trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64d9bbee77d93600fb9df0115bbee77d5366efb9df0414000329c04500fb9df0114000120d536000099f64d8000267d53600fb9df
noncomputable def c1653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665529964142) c1653trl c1653trr
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2665430891442) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bbec07ddf773eee00240038000), (unpackWindows 9 3 5 0x4d9322a600419362a6c041402280020000), c1653t⟩
theorem c1653tll_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tll.values = true := by
  decide +kernel
theorem c1653tlr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlr.values = true := by
  decide +kernel
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732582538700) c1653tll c1653tlr (by decide +kernel) c1653tll_closed c1653tlr_closed
theorem c1653trl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trl.values = true := by
  decide +kernel
theorem c1653trr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trr.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665529964142) c1653trl c1653trr (by decide +kernel) c1653trl_closed c1653trr_closed
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2665430891442) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 17679361597
noncomputable def c1654tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19961f77de401157ddf7901050007de401147ddf7915961f77de400007dddf015960007dcc000000006000005f7779000080026aa19960007dcc
noncomputable def c1654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x200025558002000050e00087ddd4f80025f7753e000004d60472c9800038266597ddf79000000032010001bbbc8060ac8000382
noncomputable def c1654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483474435556) c1654tll c1654tlr
noncomputable def c1654trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2003eeead596000099f6658000267c1050000ca722b37ddd9bb2ccdf7766ecb32001d9b88ac9f7766ecb327ddd9b80450000483
noncomputable def c1654trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6659bbef37d99600fbcdf0115bbef37d5966efbcdfcb33bbeeecc04500fbcdf22b203eeecf2cc80fbbb322b3bbeeecd59600fbcdf
noncomputable def c1654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 653245355) c1654trl c1654trr
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 596060960366) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bbec07ddf773eee00240038000), (unpackWindows 9 3 5 0x659922b200419962b2c041402280020000), c1654t⟩
theorem c1654tll_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tll.values = true := by
  decide +kernel
theorem c1654tlr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlr.values = true := by
  decide +kernel
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483474435556) c1654tll c1654tlr (by decide +kernel) c1654tll_closed c1654tlr_closed
theorem c1654trl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trl.values = true := by
  decide +kernel
theorem c1654trr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trr.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 653245355) c1654trl c1654trr (by decide +kernel) c1654trl_closed c1654trr_closed
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 596060960366) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 17679569217
noncomputable def c1655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304ff00fc33f003040f0c3c333000c03303cc0cf0
noncomputable def c1655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3cc8cf23fc83cdcf340cdcf04fc1c334c32
noncomputable def c1655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1655tll c1655tlr
noncomputable def c1655trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333cf38fce00cf0ce3338f0e0c3b30e03383ce
noncomputable def c1655trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc3f303cf0f3cfcc33f
noncomputable def c1655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1655trl c1655trr
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1655t⟩
theorem c1655tll_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tll.values = true := by
  decide +kernel
theorem c1655tlr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tlr.values = true := by
  decide +kernel
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1655tll c1655tlr (by decide +kernel) c1655tll_closed c1655tlr_closed
theorem c1655trl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655trl.values = true := by
  decide +kernel
theorem c1655trr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655trr.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1655trl c1655trr (by decide +kernel) c1655trl_closed c1655trr_closed
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 17679593217
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f20f3c803cd03f3430320030403c1000c000f0033c000cd
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f33000fc033f0333800330ffc8000e003380333
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 17679649217
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff4fc10f073c103f40c1cfc0ff033c003003c30f00fc30c1
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fc0cc03f03fcfce0f3b3cec33800e30380ce3338033
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 17679681217
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00f00304c32
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 17679857217
noncomputable def c1659tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cfc0ff00004cf000c00f0c3c03f0
noncomputable def c1659tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83cdcf3400d0f073c13f040cd
noncomputable def c1659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1659tll c1659tlr
noncomputable def c1659trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3b3ce3f3b0ce0038c0e0338cce
noncomputable def c1659trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f03cf0f300fc0ff
noncomputable def c1659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1659trl c1659trr
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1659t⟩
theorem c1659tll_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tll.values = true := by
  decide +kernel
theorem c1659tlr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tlr.values = true := by
  decide +kernel
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1659tll c1659tlr (by decide +kernel) c1659tll_closed c1659tlr_closed
theorem c1659trl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659trl.values = true := by
  decide +kernel
theorem c1659trr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659trr.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1659trl c1659trr (by decide +kernel) c1659trl_closed c1659trr_closed
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 17679889217
noncomputable def c1660tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304ff00fc33f003040f0c3c333000c03303cc0cf0
noncomputable def c1660tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e3cc8cf23fc83cdcf340cdcf04fc1c334c32
noncomputable def c1660tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1660tll c1660tlr
noncomputable def c1660trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc333cf38fce00cf0ce3338f0e0c3b30e03383ce
noncomputable def c1660trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc3f303cf0f3cfcc33f
noncomputable def c1660tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1660trl c1660trr
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1660t⟩
theorem c1660tll_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tll.values = true := by
  decide +kernel
theorem c1660tlr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tlr.values = true := by
  decide +kernel
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1660tll c1660tlr (by decide +kernel) c1660tll_closed c1660tlr_closed
theorem c1660trl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660trl.values = true := by
  decide +kernel
theorem c1660trr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660trr.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1660trl c1660trr (by decide +kernel) c1660trl_closed c1660trr_closed
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 17679905217
noncomputable def c1661tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f34cfcd00f3403c103f04c3cdcffc003f00ffc030f0000c000f0cc3c000c1
noncomputable def c1661tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ecfc38300ecffc8000ecc03833f2ccfc83f32cc0c80f32cfcc83ff2
noncomputable def c1661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1661tll c1661tlr
noncomputable def c1661trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cc0cf3cff380fce0ff3800330cf3b3cce00f380cce0c33b30ce0f33b33ce
noncomputable def c1661trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff033fcccff30ffccf3f003fcc03f33fcc003f03cfcc0ff
noncomputable def c1661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c1661trl c1661trr
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1661t⟩
theorem c1661tll_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tll.values = true := by
  decide +kernel
theorem c1661tlr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tlr.values = true := by
  decide +kernel
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1661tll c1661tlr (by decide +kernel) c1661tll_closed c1661tlr_closed
theorem c1661trl_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661trl.values = true := by
  decide +kernel
theorem c1661trr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661trr.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c1661trl c1661trr (by decide +kernel) c1661trl_closed c1661trr_closed
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 17679969217
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320ff73fdcf070c10f04fc13fc03f0cfc30f000c00f033c00c1
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff03300fc0ff3f383cecf3b0ce30380ce3338033
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 17679985217
noncomputable def c1663tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd0030403c103f0730f0000c000f00c3c00ff0
noncomputable def c1663tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce00038300ecc0383ff20c0cb303203fcb3ff2
noncomputable def c1663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1663tll c1663tlr
noncomputable def c1663trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0330ff3b3fce000cf33cecc33803ce0cf380fce
noncomputable def c1663trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc3ff03ffcc0ff000fcc03f003fc03ff
noncomputable def c1663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1663trl c1663trr
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1663t⟩
theorem c1663tll_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tll.values = true := by
  decide +kernel
theorem c1663tlr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tlr.values = true := by
  decide +kernel
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1663tll c1663tlr (by decide +kernel) c1663tll_closed c1663tlr_closed
theorem c1663trl_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trl.values = true := by
  decide +kernel
theorem c1663trr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663trr.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1663trl c1663trr (by decide +kernel) c1663trl_closed c1663trr_closed
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 2) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 18956801237
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303300c100c00f000303c1
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 18956809257
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f0033000d
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 18956849257
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f0033000d
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 18956801277
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce00ccc3303043c100c00f0033000e
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 18956801337
noncomputable def c1668tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0333c0c0c30f0c0fc000c00c033003c0c0c
noncomputable def c1668tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00cc00e0c380ceff300c1f3303cc3f303c1
noncomputable def c1668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1668tll c1668tlr
noncomputable def c1668trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300ffcf30fccff3fccc0f3f0cc3333ccccf3
noncomputable def c1668trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c1668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1668trl c1668trr
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668tll_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tll.values = true := by
  decide +kernel
theorem c1668tlr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tlr.values = true := by
  decide +kernel
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1668tll c1668tlr (by decide +kernel) c1668tll_closed c1668tlr_closed
theorem c1668trl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668trl.values = true := by
  decide +kernel
theorem c1668trr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668trr.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1668trl c1668trr (by decide +kernel) c1668trl_closed c1668trr_closed
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 18956961357
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc33003800203080ce03040010c0400c00c00f003303c1
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 18957281357
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f00c040c2
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 18957441357
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f00c040c2
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 18957921357
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f00c040c2
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 18958081357
noncomputable def c1673tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0100f300fcc00c0400cc000c000f0033c00ccc
noncomputable def c1673tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc2003080cc200f08030200f040002030080f02
noncomputable def c1673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1673tll c1673tlr
noncomputable def c1673trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330303800ce033383033
noncomputable def c1673trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f00cfc33f30fccc30f30f3cc3ff3
noncomputable def c1673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1673trl c1673trr
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1673t⟩
theorem c1673tll_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tll.values = true := by
  decide +kernel
theorem c1673tlr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tlr.values = true := by
  decide +kernel
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1673tll c1673tlr (by decide +kernel) c1673tll_closed c1673tlr_closed
theorem c1673trl_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trl.values = true := by
  decide +kernel
theorem c1673trr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673trr.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1673trl c1673trr (by decide +kernel) c1673trl_closed c1673trr_closed
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 18958241357
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf080fc20030800c100f040cc200c0403cc03f300cf0000c000f0003300f01
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc3ff30f3cc33f3000fc033303ccc0033003380cce0c0cc30f3
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 18959521357
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc0c10f040cc00c00f00c040f2
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 18959681357
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc003f003380ff2000380033003c800c100f0400cc000c000f000c0403f2
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 18956961377
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f00330302
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 18957121377
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f00330302
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 18957281377
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f00380ce00cc3c10c080cc00c00f003040c2
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 18957441377
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3803c103f0403020033030cc000c000f000fc000c1
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003cc003f0c0fc30330033803ce000ccf033
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 18957761377
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33380c0e003380f0200f040302000380fcc0333003cc033c00030030c000f00033000c1
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f030fc033f0ffcc3cf30cfcc003f0fccc333303ccc3c330c0cc0c3300ccc30f3
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 18957921377
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0003800ce000cc00c100f0400cc000c000f0030040302
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 18958081377
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x338000e030380302000080c0203c0800c100f300fcc003300030003c00cf00333003c1
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0c3f00cfc3ff30f3cc33f3000fc3f330cccc0f330f0cc00330c0cc0c3300ccc30f3
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 18958241377
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcce0303800ce03c0803c100c08000e03f300ccc00f300cf0000c000f00033000c1
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f030fc033f0ffcc3cf30cfcc003f0fccc333303ccc3c330c0cc0c3300ccc30f3
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 18958721377
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f070cc03070f000c00f003330c1
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc0cec338033fcc800e0ccb3323ccb00e
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 18959041377
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc800c100f0403cc000c000f0003300fcc
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33f30ffcc30330003800ce000cc30f3
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 18959361377
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf320003800c100f0403320033003cc000c000f0033c00fcc
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3ff3000fc033f0c3cc3cf30333800330c0cc33f3
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 18959521377
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc80cc100f040fc10033030cc000c000f000fc000c1
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc00f3000fc303f000cc303300c3800ce00f38f033
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 18959681377
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc80ff200cc80f32033c80fcc0030400cc000c000f000f3003c1
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc33f30ffcc003f0c0cc30f3003380cce000cc3cf3
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 18956801397
noncomputable def c1690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300ccc33f0cc0ce0f0400e0c383ce
noncomputable def c1690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1690tll c1690tlr
noncomputable def c1690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3fcfff300ffcf3fccc0f333cc3f3
noncomputable def c1690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1690trl c1690trr
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1690t⟩
theorem c1690tll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tll.values = true := by
  decide +kernel
theorem c1690tlr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlr.values = true := by
  decide +kernel
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1690tll c1690tlr (by decide +kernel) c1690tll_closed c1690tlr_closed
theorem c1690trl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trl.values = true := by
  decide +kernel
theorem c1690trr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trr.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1690trl c1690trr (by decide +kernel) c1690trl_closed c1690trr_closed
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 18956945437
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff073c13f070c1f3f00c10f070fcf0f00fcc3c0030f0c00f030f0cfc
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0fff0cc03330cc03f3f383cecf380cef3f400ec33bfce
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 18956809457
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c3c00fc00c303003c30fc
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc33803330cf00e3f04c0d00380ce
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 18956865457
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f003f0c0d
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 18956809477
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03f00ccc0e033b0330f340c10f04cf000c00f003f000e
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 18956889477
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7cfc03043c1f3c00fc00c00f033c0cfc
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00cf03330cfc0efff400e30380ce
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 18956801537
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe03380c13ff3ffc0f04cfcf3f03f000c00f003f03fc
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc3300ccc3300fc0ff
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 18956801557
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0ce00ccc3303043c100c00f003f000e
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 18957281577
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e033803303043c100c00f003f03c2
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 18957761577
noncomputable def c1699tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd696001f3711758007cdcbe96001f3700001f346b80000000060000200079a000087cc66800e40007cdc
noncomputable def c1699tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbeb403e74b9c8b80f9d2e45f403e74b8002000040e00019a3480400000f3711000198cdc4400700f9a22
noncomputable def c1699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1699tll c1699tlr
noncomputable def c1699trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3900002e7eebb8000383d2ee0000e0c044000038300087cd10d8007000744e001c7cc5139c8b8000383
noncomputable def c1699trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd6b4001d79d17d00075e7beb4001d79c04400f98d3be960002e7f5a58000b9f039003e6f1dc8b80075e7
noncomputable def c1699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1199772273567) c1699trl c1699trr
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688572624174) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93e687cc40038000), (unpackWindows 11 3 5 0x1ad6afad22fa722e003b5a5df4b45d607200020000), c1699t⟩
theorem c1699tll_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tll.values = true := by
  decide +kernel
theorem c1699tlr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tlr.values = true := by
  decide +kernel
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1699tll c1699tlr (by decide +kernel) c1699tll_closed c1699tlr_closed
theorem c1699trl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trl.values = true := by
  decide +kernel
theorem c1699trr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699trr.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1199772273567) c1699trl c1699trr (by decide +kernel) c1699trl_closed c1699trr_closed
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688572624174) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 18957921577
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc003f0003800ce000cc00c100f0400fc000c000f003c0403c2
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 18958081577
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f08000e03c0800020300803c2003040cfc03ff00cf0000c000f0003f003c1
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f03cfc3ff30fccc33f3000fc0c330f0cc0033003380cce0c0cc0f33
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3086) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3086) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 18958241577
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc20030403c100f0800fc000c000f0033c00ffc
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0cfcc3ff3000fc3033003380cce000cc0f33
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 18958881577
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff043f20f073c13f070fc03070f000c00f003f30c1
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffcce00ccc33033b0ce3fcbff20038cce
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 18959361577
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23ad00f9d2e222203e74b911d00f9d2e0008000103800066ad201000003cdc4400700f9aa2d696001f3711158007cdc8e96001f3700001f356b80000000060000200079a00390001f3700000003201
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x35ad00075e74474001d79e3ad00075e7011003e635e3a58000b9fd6960002e7c88880075e703900002e7e2bb8000383d2ee0000e0c044000038300087cd50d8007000744e722e0000e0d1158000b9f
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688572624174) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cd40038000), (unpackWindows 12 3 5 0xd6b51d6911d1111001dad2e3a5a22b039002200020000), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688572624174) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 18959521577
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc803c103f0430fc000c000f0003f000c1
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fc30330033803ce000ccf033
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 18959841577
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8eb403e74b917880f9d2ebc7403e74b800266af40e000003cd844002000040e001803e6a8800000032018e96001f3735a58007cdc0310001f370000000018000019abc60000200079a0bc56001f37000055e3201
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xd6b4001d79ef1d00075e78eb4001d79c88b80f98d700007cd5ecc0441f35bbf45e2001d79e3a58000b9f03100002e7ef158000b9f8aee0000e0c006000744e01100000e0d88b8000383d2ee0000e0f5a58000b9f
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3688572624174) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93e6b9abc0038000), (unpackWindows 13 3 5 0x6b5a8eb578e888ba2f10019ad2e3a5de2b031002200020000), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3688572624174) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 18956801597
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf380330f0400e0338cfcf3f03f000c00f003f00c1
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0cc3f300fc0ff
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 24076961257
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f030800e03380c10f0400c00c00f00004002
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 24076961457
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0403c00c00f0c3c0c01
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00ec0080c2c3080ce
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 24076961477
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c003c00c303003c00c1
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00e30080c2c30b00e
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 24077129217
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0400d00c00f003040c2
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 24078561237
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133070f000c303003c0c0c
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00e3f040f2c3cb00e
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 24078729217
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1c304cc10f070f000c303003c00c1
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00e30340f2c3cb00e
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 24078953217
noncomputable def c1714tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcd03043c10f343f03fc0cf000c00f0f3c3ff0
noncomputable def c1714tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc38c0ef03830e3fcbff233cbcf20fc800e
noncomputable def c1714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1714tll c1714tlr
noncomputable def c1714trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0330ccf3333f3bfce333bcce0f38033
noncomputable def c1714trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffff3f03ff0ff0cff33fcfcc03fc0fcf3f
noncomputable def c1714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1714trl c1714trr
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1714t⟩
theorem c1714tll_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tll.values = true := by
  decide +kernel
theorem c1714tlr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tlr.values = true := by
  decide +kernel
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1714tll c1714tlr (by decide +kernel) c1714tll_closed c1714tlr_closed
theorem c1714trl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714trl.values = true := by
  decide +kernel
theorem c1714trr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714trr.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1714trl c1714trr (by decide +kernel) c1714trl_closed c1714trr_closed
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 24079033217
noncomputable def c1715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03043c10ff7cf000c00f033c03f0
noncomputable def c1715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bff200383f203c8cf2f3c8ff2
noncomputable def c1715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1715tll c1715tlr
noncomputable def c1715trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffce00cc3ce0338ccef338fce
noncomputable def c1715trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff00ff03f03fc3ff
noncomputable def c1715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1715trl c1715trr
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1715t⟩
theorem c1715tll_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tll.values = true := by
  decide +kernel
theorem c1715tlr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tlr.values = true := by
  decide +kernel
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1715tll c1715tlr (by decide +kernel) c1715tll_closed c1715tlr_closed
theorem c1715trl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715trl.values = true := by
  decide +kernel
theorem c1715trr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715trr.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1715trl c1715trr (by decide +kernel) c1715trl_closed c1715trr_closed
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 1165009437
noncomputable def c1716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fcc0cf0f3c033000c0c30f0c0f30
noncomputable def c1716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c1716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1716tll c1716tlr
noncomputable def c1716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f340c10ff0ffcfff00cd
noncomputable def c1716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e03083c20038033
noncomputable def c1716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1716trl c1716trr
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1716t⟩
theorem c1716tll_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tll.values = true := by
  decide +kernel
theorem c1716tlr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tlr.values = true := by
  decide +kernel
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1716tll c1716tlr (by decide +kernel) c1716tll_closed c1716tlr_closed
theorem c1716trl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716trl.values = true := by
  decide +kernel
theorem c1716trr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716trr.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1716trl c1716trr (by decide +kernel) c1716trl_closed c1716trr_closed
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 1165017437
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303340c2003830100c0c3000f00c1
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 1165033437
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1000f0033c03cf033f0000c030300c3c03ff0
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc003300ccc0cc200f340fcd00308000e
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 2) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 3724961537
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f030800e03380c10f0403c00c00f00004002
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 16524961537
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f0403c00c00f0c3c0c01
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cc00ec0080c2c3080ce
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 17804961537
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c003c00c303003c00c1
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00e30080c2c30b00e
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 21645233217
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3300fc00e03380330f0403d00c00f003040c2
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 2445249217
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f0403d00c00f003040c2
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 16525249217
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c10004c0100c00f0c3c00c1
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cf0c2000b002030800e
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 17805249217
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1000700100c00f0c3c00c1
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cf0c20008c02030800e
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 15245497217
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030800e00cc0c100c0c300c040cd
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 15245513217
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0030400cd00f3433f0000c030300c3c03ff0
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc003f00cfc033303308000e000cc0f33
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 1 3 2 0x0), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 2) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 15245577217
noncomputable def c1728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040fd00c0c3003040c2
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1728t⟩
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  decide +kernel
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 1165761217
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e00cc33303083c200c0330030400e
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 1166609257
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x133653f55004cbed3d54cc32000f55004c814fd540132a53f5500005a769900132000349099d00769900000000060344380001800000a7da64004ca9f69c0
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33a20003b1d267400294f40003ed320100013b4c80619d000050d0132fb29fa099d000020101320529fa004ca94a7e801336529fa00000003201
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3508048799720) c1730tll c1730tlr
noncomputable def c1730trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x800018380020009cb20008fb4ed9404c8ed3869ce880000e08998014fb650008a53ed9499d3eca53d2674a5294f499d594a53d2674a7d9534002594fb65
noncomputable def c1730trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x46594fadb0118fb4eb6f3060003adb0118053eb6c046294fadb0008a7d99380025a7664e0008a7d72c80025a75cb2266001d99380460000483
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 659277962418) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 660621010237) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b29f600ecfb4eca7a94f029efb2aca5294a029400280018000), (unpackWindows 7 3 5 0x4ceb30c809926619d100020000), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3508048799720) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trl.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730trr.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 659277962418) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 660621010237) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 1166617257
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f2003803203370cd03c80c1cc04f01c00403030c0c0c0c070c1
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
