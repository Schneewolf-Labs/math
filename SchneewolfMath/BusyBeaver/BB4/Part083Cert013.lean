import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c1598M : Machine 4 := unpackMachine4 8387095487
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfc0f30cfc0d03cbc3300c7c3c33f003c0003c0030f0c0d
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 8387103487
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3f03c0f23037c0df0cccfc00c4c3c0003c00f0f000d
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 8387119487
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3303c8c330fccc0d33f003130f0000f00003cf0f3c0d
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 8387151487
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f3c33f0031f0f033c0003c0030f0f3c
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf0fcfc0f333ccf3f0c80f2f0cfcf3
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 8387175487
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0c3c0003c0000f3c3c
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f3303cc3330f7c3d03cbc33
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 8387183487
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4ffcfff03f133f0f3cfcf0c3c0003c00f0f3cfc
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcfffcfcf30fcfc0f0fcbffd03c83fd33f7cfd3ff7c33
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 8387199487
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3130f7f3c0cf0f3c33f3cc030f03000003c00fc03c3c
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0fcfc0f033ff3333cc0f23cf7f3df0cfcf3
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 9667063487
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037331c3c73f100c70310000cfc3ff0331
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3c3f303c8cf23fcbc0f
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 9667095487
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0f230cc3f333f00310003c0000f0c0d
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 9667103487
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0f20fcc00d0000cfc00c4c0d
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 9667119487
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f3003cc0d0000cfc00c40f2
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 9667151487
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c833d3cf7c3200c43310000cfc3ff0c3d
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0fcfc0ff3c8ff2ffcbf0f
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 9667175487
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303c0f20fcfc0f00f40310cc40fc00000c033f0c3d
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 9667183487
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0fcc0f20fcbc0f3cf43f130f4ffc0000cfc00c40fd
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 9667199487
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f3f03ff0f0cc4c3d0000cfc00c40f2
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 10953447487
noncomputable def c1613tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c403f1f00c40031300c4c0f10fff033fcfcff030fc000003f3cfc3f3fffc
noncomputable def c1613tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc83ff23cfcbf0f20cfcbf3f20c3c80f32003c8cff1f0fc40ff1f3fc4f0f2
noncomputable def c1613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1613tll c1613tlr
noncomputable def c1613trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f3ffc383f0e3fc380cf3fcc38330e3cc38f00efffc8300efc0380f0e
noncomputable def c1613trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c0fcf3cf3ff3cf0ff3ff0cf00f3ff00f3ffccf00f3c33c33cf
noncomputable def c1613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1613trl c1613trr
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1613t⟩
theorem c1613tll_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tll.values = true := by
  decide +kernel
theorem c1613tlr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tlr.values = true := by
  decide +kernel
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1613tll c1613tlr (by decide +kernel) c1613tll_closed c1613tlr_closed
theorem c1613trl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613trl.values = true := by
  decide +kernel
theorem c1613trr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613trr.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1613trl c1613trr (by decide +kernel) c1613trl_closed c1613trr_closed
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 10988647487
noncomputable def c1614tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c830f23c0cbf03203ccbf3fcffff030fc000003f3cfc3f00031
noncomputable def c1614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e00cfbfff20c0f8f03efcfc83ff2fc3c833f23cfc8fff2
noncomputable def c1614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1614tll c1614tlr
noncomputable def c1614trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33c03c0cf300fccf3f30fcf8ff3e3ccfbf33e03cfbff3e
noncomputable def c1614trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf03f3c3fcf00f3c33cf0c33cf0cffc33cf3cf
noncomputable def c1614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1614trl c1614trr
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1614t⟩
theorem c1614tll_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tll.values = true := by
  decide +kernel
theorem c1614tlr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tlr.values = true := by
  decide +kernel
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1614tll c1614tlr (by decide +kernel) c1614tll_closed c1614tlr_closed
theorem c1614trl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trl.values = true := by
  decide +kernel
theorem c1614trr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trr.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1614trl c1614trr (by decide +kernel) c1614trl_closed c1614trr_closed
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 10998247487
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303cc3e0fcfc0f03c80310cc40fc00000c033f003e
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 11004647487
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03c0fe0fcff0f30f80f20fc8ffc0000cfc00c4f3e
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 12227055487
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0330fcc00f00c400d0000c0033f00f2
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 12227095487
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0330fcc00f00c400d0000c0033f00f2
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 12227103487
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0330fcc00f00c400d0000c0033f00f2
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 12227175487
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f303fc0f0fcc0f200cc00f0cc4cfc00c4f000000c00030003d
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 12227183487
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c40f100f4cfc0000c003c00ffc
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 12227191487
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c0330fcc00f00c403d0000c0033f00f2
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 14787095487
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfc3f30cfc0d03cbc3300c7c3c33f003c0003c0030f0c0d
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 14787103487
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0d03c83f300c400d0003c0033f0c0d
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 14787175487
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff0f40f20fcfcfc00c40fc0003c0033f0c3d
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 14787183487
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd00c43f130f7cfc3ff3c3c0003c0033f3ffc
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc330fcfc3ffff40f2f3f43fd3ff43f2
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 16079847487
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f20033800f2cc0c7f031c03c80031c00c730fc0000030fcfc3f03031
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03ffc0ff003ffcfcc003ff00ff03f3f0fcff0cef0338f0ce00fccf3f3
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 2) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 16111847487
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe0fcfc310000cfc00c40f2
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 17375847487
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3f330ffc3ff0c80f20000cfc00c7c0e
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 17388647487
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f3f0fccfff0c80f20000cfc00c7c3e
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 17398247487
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3e0fcfc3f00c7c320000cfcf3f00f2
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 17404647487
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c83f2f0f80310000cfc3ff3c32
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fc3f30ff8ffefffbc3f
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 17407847487
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f3f0fccfff0c80f20000cfc00c7c3e
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 18627095487
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfc3f30cfc0d03cbc3300c7c3c33f003c0003c0030f0c0d
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 18627103487
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f0ffc0d03cbc3300c400d0003c0033f0c0d
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 18627175487
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc33f0f40f20fcfcfc00c40fc0003c0033f0c3d
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 18627183487
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fd3ff00310003c0033f03f1
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f3f0ffcff03c83f20ff4ffdfff7c33
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 21187047487
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfcfc3f00c400033f00f2
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 22467063487
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334c00df003430cdfc3f000310000030fc3c3f30031
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3cfcff3f33c0fc03f3003c8c0f2f03c833f3
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 22467095487
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f3cfcf0cfc30f3c3c0003c0000f033c
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf3f3cc3f303c8c33f034ccdf337c33
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 22467103487
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f03c83f3f0fc30d0000cfc00c4ccd
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 22467119487
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcfff0fc3f20fcc33f3f340f13334ffc0000cfc00c40f2
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 22467175487
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00c433133f43fc00003c033f0ffc
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f03c83f3f0fccff
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 22467183487
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fcc0f20fcbc3f0ff43f133f4ffc0000cfc00c4ffd
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 22467199487
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fc3f20fcfcff3ff43f133f4ffc0000cfc00c40f2
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 23759847487
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce33c83f23fc80310000cfc3ff00f2
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ffcfff0ff0fcf03ff0ffcff
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 23775847487
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0fcfc3f0cfc0f20000cfc00c4cce
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 23788647487
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ff83f333f80f2f0f80310000cfcf0cbcfe
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 23791847487
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f33f83f300c400033f00f2
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 23798247487
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe00c433103c83fc00003c033f0ffc
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3ff83f3f0fccff
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 23804647487
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f30ff8ffef0fc0f20fc8ffc0000cfc00c4cfe
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 23807847487
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f3ff83f3f3fc0f20fc8ffc0000cfc00c4cfe
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 25027047487
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f20fccffc0000cfc00c7c3f
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 16067079547
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3403cdc0f34300dc0034c00dcc03700313c3f000310c3f000000c0033000cc3f0000d
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff003ff00ff0cfcf03f330fcf33f3300cc0033c00cf00f2ccf3400f2303c803f3
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 710343547
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c4031f0c7cf1cff0cfc0ff00fc000303cc3f0ffc
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f30f38ccef338fce03c8ffdfff7cfdf0f4cfd0ff43f2
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 726343547
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3df3c7f3103c7ff100c4cfc3ff0f3c000033cfcf3c31
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3f3383f23338fcefff43fd3ff4cfdfcf40fdf3f40f2
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 729543547
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf4ff133c7cf1ffc7c310cc4ffc0000cfc00c7f31
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcc3ce333bcce3f38ffdfff7cfdfcf4cfd0ff40f2
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 732743547
noncomputable def c1658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4cfc0000c3c3cf0ffc
noncomputable def c1658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3dffc4c3df0f7f3d
noncomputable def c1658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1658tll c1658tlr
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffce03cfccefc38cce3f3830e303bc0e03c8ffdfff40320038f0e
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1658t⟩
theorem c1658tll_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tll.values = true := by
  decide +kernel
theorem c1658tlr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tlr.values = true := by
  decide +kernel
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1658tll c1658tlr (by decide +kernel) c1658tll_closed c1658tlr_closed
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 758343547
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c7c310fc4ffc0000cfc0ff3ffc
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3fbffdf3f43fd3ff40f2
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 761543547
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83f303c8ffdfff4cfef3f7c3d33f40310000cfcf0c43fd
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 764743547
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40310000cfc3ff3c31
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfefff40f20fcbcfe
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 710351547
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff33fc3ff30fc000303c03f0cfc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333383ce3f380f20fc4ff10ff43f2
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 16067159547
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f333fc3fd03cbc3300c4c3d0003c0033f3c3d
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 745463567
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc334c00df003430cdfc3f000310000030fc3c3f30031
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc03f30cfccf3f30cff8f3fe303cbc0f200ffbf3fe
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 8428647567
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230f80f2f0cbf32f3c8cfc3ff0f3c000033cfcf0031
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffff83f3f33fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 21228647567
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c7c3203c8ffc0000cfc0ff3ffc
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 18627095587
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33f00313034c3c0003c0000f3c3c
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03fccfff3fcc3ff0cc0f30fcfc3f
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 18627103587
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff0ffc3f303cbc33f0fc00d3034cfc0003c0000c7c0d
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 18627175587
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403130f4cfc0003c0003f3cfc
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 18627183587
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0f40fd33f40310fc4cfc0003c003ff0c3d
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3fff40f20fcbc3f
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 2051055227
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0313337ccd03330cc000000cc030031
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cbcf20fcfff3
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 3331055227
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0cd3337ccd00c7031000000cc0300cd
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cbcf20fcfff3
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 8451055227
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c30f200fcc30cd030c4cc31003c8003130030cc0c03c000000c00030c00c3c00c031
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 2) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 9731055227
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc40031300c4c00c000030000c0f00cf0c
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3cf200fcc30f20c3343ccd003c80cf2
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 2) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 14851055227
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8ccdf3340f2f330031000300c3333031
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3f3c83f3cfcfff3
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 16131055227
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f3340f2c3cb031000300c00c4ccd
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 21251055227
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03130030cf0c000c40fc0000030000c0f030fc0
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff033c83cf200fcc00f233cc430cd0f33430f2
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 22531055227
noncomputable def c1678tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x396929b5e6cb4b95db6d5312e576db54b4b80536d525cb36bb9349470daee4d312e014db54972c002a4d396900005288e2400014a009c00029140000000040138900005080270daee45251c000a934
noncomputable def c1678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x251c000a6c9972c0029b2409c000a6c9b4a35db70f6d28814dc3dc4a205370f7128d76dc3d0012011707400000022810000daeca053896db5e6c8e24a6d79b39696db5e6c8e25b6d79b0004d765c1d
noncomputable def c1678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342489452140) c1678tll c1678tlr
noncomputable def c1678trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8a7483b4a35db6b8b128d76dae2c4a20536b88004814dae2b4a20536b88004d76dae2b4b95db5f6ad2e014d7dac4b80535f6800000453820270daedb2651c36bb6c900015d94e0b12e576d7da
noncomputable def c1678trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4e25b6be3ce3896daf8f38e24a6be3cf96929af8f34e24a6be3cf9696daf8f34e25b6d771e38929b5dc7e5a5b6d771f96929b5dc70000a6d769c0006db5da74e24a6d771e3896db5dc7
noncomputable def c1678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 113931395) c1678trl c1678trr
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2597170427593) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b5dedb5536b5db40a6800aaeca01140010000), (unpackWindows 12 3 5 0xc4b9697251c0138972d1c4938972d2c4a369440048000), c1678t⟩
theorem c1678tll_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tll.values = true := by
  decide +kernel
theorem c1678tlr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tlr.values = true := by
  decide +kernel
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342489452140) c1678tll c1678tlr (by decide +kernel) c1678tll_closed c1678tlr_closed
theorem c1678trl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trl.values = true := by
  decide +kernel
theorem c1678trr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trr.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 113931395) c1678trl c1678trr (by decide +kernel) c1678trl_closed c1678trr_closed
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2597170427593) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 23811055227
noncomputable def c1679tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x396e014db544e380536d531cb000a934b470002a4d311c000a934e5a400014a238900005280000000040138900005080270000a452dcb000a934
noncomputable def c1679tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d1c29b5e6cc470a6d79b2dcb29b5e6cc72ca6d79b009c29b5e6ce5b9baeed5138e6ebbb54e5b8daeed5138e36bbb548e38daeed5238e6ebbb54
noncomputable def c1679tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2443300887380) c1679tlll c1679tllr
noncomputable def c1679tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1388814dc3d8e2205370f4004b6bbc1d0013baef077968814dc3dc4715dd79b00000002281c72d5dd79b009c5775e6cb4715dd79b00048045c1d
noncomputable def c1679tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x311c000a6c900000114e0b1cb000a6c902700029b26d1c000a6c94e23baef0f6388eebbc3d4e22daef0f6388b6bbc3de5a3baef0f6dcb000a6c9
noncomputable def c1679tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3945119071293) c1679tlrl c1679tlrr
noncomputable def c1679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3146960559724) c1679tll c1679tlr
noncomputable def c1679trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x238e6ebb7da00120536b8a38e36bb7dae5b9baedf6938e6ebb7da8e380535f6b96e36bb7da0001baece0b96e014d7da4e380535f6938e36bb7da
noncomputable def c1679trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2388eebbae20000229d20c004eebbae2e5a3baeeb89388eebbae2e5a2daeeb89388b6bbae24e220536b8a388814dae20012daeeb8a388b6bbae2
noncomputable def c1679trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3945063045858) c1679trll c1679trlr
noncomputable def c1679trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9c5775dc7b4715dd771f11c29b5dc7b72d5dd771f1cb5775dc7c72ca6d771c09c29b5dc70000a6d769c0005775da7b72ca6d771ed1c29b5dc7
noncomputable def c1679trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4715dbe3cf1cb576f8f302715dbe3ced1c576f8f3b470a6be3cf11c29af8f3b72ca6be3cf1cb29af8f30270a6be3cedcb576f8f3
noncomputable def c1679trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3374862261703) c1679trrl c1679trrr
noncomputable def c1679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91649155) c1679trl c1679trr
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57389954) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6ebb6d775dd54da814d001401140010000), (unpackWindows 13 3 5 0x471c4e39cb7311c5a3802718e5adcb47114e23cb440048000), c1679t⟩
theorem c1679tlll_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tlll.values = true := by
  decide +kernel
theorem c1679tllr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tllr.values = true := by
  decide +kernel
theorem c1679tll_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2443300887380) c1679tlll c1679tllr (by decide +kernel) c1679tlll_closed c1679tllr_closed
theorem c1679tlrl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tlrl.values = true := by
  decide +kernel
theorem c1679tlrr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tlrr.values = true := by
  decide +kernel
theorem c1679tlr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3945119071293) c1679tlrl c1679tlrr (by decide +kernel) c1679tlrl_closed c1679tlrr_closed
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3146960559724) c1679tll c1679tlr (by decide +kernel) c1679tll_closed c1679tlr_closed
theorem c1679trll_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trll.values = true := by
  decide +kernel
theorem c1679trlr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trlr.values = true := by
  decide +kernel
theorem c1679trl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3945063045858) c1679trll c1679trlr (by decide +kernel) c1679trll_closed c1679trlr_closed
theorem c1679trrl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trrl.values = true := by
  decide +kernel
theorem c1679trrr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trrr.values = true := by
  decide +kernel
theorem c1679trr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3374862261703) c1679trrl c1679trrr (by decide +kernel) c1679trrl_closed c1679trrr_closed
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91649155) c1679trl c1679trr (by decide +kernel) c1679trl_closed c1679trr_closed
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57389954) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 25091055227
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334fcd00c703133370cc0f3300c000000c03333cc
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffffcc3ffcffc3f3cfcccf203cb0f2f3c8ff3
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 771055247
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f3f03c800f2303c803f33c33700310c337c00c00000c00c000c7f0cd
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 774255267
noncomputable def c1682tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031f00300031c00c7000c00000c00000030c00c
noncomputable def c1682tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2fc3340032c00cb30cd0c037300d0c334f0cd
noncomputable def c1682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c1682tll c1682tlr
noncomputable def c1682trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3f033800f3c03cf00ce303cbc0f200338c0ce
noncomputable def c1682trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c1682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1682trl c1682trr
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1682t⟩
theorem c1682tll_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tll.values = true := by
  decide +kernel
theorem c1682tlr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tlr.values = true := by
  decide +kernel
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c1682tll c1682tlr (by decide +kernel) c1682tll_closed c1682tlr_closed
theorem c1682trl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682trl.values = true := by
  decide +kernel
theorem c1682trr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682trr.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1682trl c1682trr (by decide +kernel) c1682trl_closed c1682trr_closed
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 777455267
noncomputable def c1683tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c700310c0c7c00c00000c000300300031
noncomputable def c1683tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cbf0cdc00cb30cdc0037300d0c334f0cd
noncomputable def c1683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1683tll c1683tlr
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcf33f33cfcfc3f3c0fccc3f30cfcfc0f3f0338c0f3c0338c0f2f03c800ce3033803f3
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1683t⟩
theorem c1683tll_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tll.values = true := by
  decide +kernel
theorem c1683tlr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tlr.values = true := by
  decide +kernel
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1683tll c1683tlr (by decide +kernel) c1683tll_closed c1683tlr_closed
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 780655267
noncomputable def c1684tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc00c43031cc0c7c00c00000c000300300031
noncomputable def c1684tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2c00c800f2c03cbf0cd0c33730cd3c3340032
noncomputable def c1684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1684tll c1684tlr
noncomputable def c1684trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3f033800f3c03cf00ce0003b000e00338c0ce
noncomputable def c1684trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c1684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1684trl c1684trr
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1684t⟩
theorem c1684tll_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tll.values = true := by
  decide +kernel
theorem c1684tlr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tlr.values = true := by
  decide +kernel
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1684tll c1684tlr (by decide +kernel) c1684tll_closed c1684tlr_closed
theorem c1684trl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684trl.values = true := by
  decide +kernel
theorem c1684trr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684trr.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1684trl c1684trr (by decide +kernel) c1684trl_closed c1684trr_closed
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 790255267
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d9e2af2cd40005792d254d9e0002cd40048045b1db3ed5c571c000000022810013c556c74004e2bc958026d5e2a1500048abc95800342af15200000000100b3ec000040009b000281400358af1522cfb0055c70
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9b578d7c30000aa9d20c09b000d7c3026d5c578f936862bc6aa026c01578f800008a74834da00001a2800000453820001c554e09367e2b8ad94d9e000ab653678ab8ad900015e2aba53680abc6aa
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1333556661045) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18af055e62b815715c578aa8055af1401140010000), (unpackWindows 4 3 5 0x26c9b3c0048000), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1333556661045) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 793455267
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cdcc337333100cc43331cc03400310c0c4c00c00000c00030c333031
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f330fccccce303380cce303cc0cf2c33c800f2cf3370032c03c800ce
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 806255267
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc037300d3c034f0310c0c73031fc0c7f00ccc030f00c30030000030003c0000c0300031
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf0f3fc3cc30f3fc3f8c0f3cc3cf30fe303f830fe003cb0032300cbc032003f8f0fe
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3300), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 2) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 809455267
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3303f8c0f3003c830cdc00c800fe0c0343031cc0c4c00c00000c000000c7300d
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 822255267
noncomputable def c1689tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1a45a00254e7000969984a499000090998566800024e66159a0001e09984a580000000000801a45a000002000096800024850001e39984a58
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x25a44266168d4000066159e2525a44000068d4000900215a1d6916800997211a45a54e65c840000000021404000984a65a1d
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 462182855036528) c1689tll c1689tlr
noncomputable def c1689trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x969239984d2a0000212991c08969200000d0a25a48266134a800006612997925a44000265a496910953996925a44e54e65a4000000214702
noncomputable def c1689trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x969984d452c00002991c90300968000d452d169c395395660096953998519169c0000956645a70254e559800000851c903
noncomputable def c1689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2585572827462) c1689trl c1689trr
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165550480710197) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xe66109985539984a64009954e54009539538254e661280085000080000), (unpackWindows 5 3 6 0x1a45a009689691000240000), c1689t⟩
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tll.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tlr.values = true := by
  decide +kernel
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 462182855036528) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689trl_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689trl.values = true := by
  decide +kernel
theorem c1689trr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689trr.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2585572827462) c1689trl c1689trr (by decide +kernel) c1689trl_closed c1689trr_closed
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165550480710197) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 831855267
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc3373031cc03430cdf0030003100000c000300303031
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f30cfcf33f3f03f8c0f3003c800fe303fbc0f3
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 774255287
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03c8f0cd0c33730cdfc3340031c00c4c00c00000000cf00303031
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcc33f330fcfc3f3ccfcf003300fcf00cef03c800ce000cf03f3
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 2) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 777455287
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf2c03c8f0cd0c33730cdfc33700310c0c7c00c00000c00c000c4000d
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3f0fcc33f3ccfcc03f3c0fcf00cef03c800cec00ccc3f3
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 2) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 780655287
noncomputable def c1693tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c700310c0c7c00c00000c000300300031
noncomputable def c1693tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03cbf0cd0c33730cd3c3340032
noncomputable def c1693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1693tll c1693tlr
noncomputable def c1693trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc0cec00cf00ce0003b000e00338c0ce
noncomputable def c1693trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcfc3f300fcf03f330fcc33f3
noncomputable def c1693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1693trl c1693trr
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1693t⟩
theorem c1693tll_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tll.values = true := by
  decide +kernel
theorem c1693tlr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlr.values = true := by
  decide +kernel
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1693tll c1693tlr (by decide +kernel) c1693tll_closed c1693tlr_closed
theorem c1693trl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trl.values = true := by
  decide +kernel
theorem c1693trr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trr.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1693trl c1693trr (by decide +kernel) c1693trl_closed c1693trr_closed
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 790255287
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4804591d001361164764e5800028100000008a0400046c228102651b09c5009900b663800000000400000323610002640009c5009946b6638
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c9cc8d962d3273235b2e0000229d20d327000058b00016114e080005991b2600135b323264e5d991ad900000114e093270005b2e
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1231866057) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x46b6646c02d991ad991ad985b32c228045000b1b080010000), (unpackWindows 4 3 5 0x26499380048000), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1231866057) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 796655287
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4da368d1026602e28d409980b68d1001368e2874000000228100120116874004c718a1d026968e2d8009a46d1b6002698b46d8133a0005b600000000040009a000271402685b46d828e58000281
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d1c000162c004970d9d300011c1d20c00496d1c4e0000229d20c00063074834d1c00170b800062d1c26000168e3098000471838200000114e080005a3838200011b4709809a00b86ba
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1282500817) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4718b47002e238b5a36016d8b4636896d1008a00140010000), (unpackWindows 5 3 5 0x13402669a380048000), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1282500817) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 806255287
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f2fc33400f2cc33730310c334f0cdc00c7300c000c7c00c00000c00c0c0303031
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f3ccfccf3f3f0fcf03f330fcc33f3300cfc0fec00cf00fef03c800fe303f803f3
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 809455287
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23c337f0cd0c334300dcc03730cd0c0c40031c00c4c00c00000c000f00333031
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f3ccfccf3f3f0fcf03f330fcc33f3c00ccc0fef03f800fe303cbc0f2c03f803f3
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 822255287
noncomputable def c1698tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cba3237638026402dd8e1cba00b76380264c8dd8e0099000271400000000400000323710072e80001c5009946e2714
noncomputable def c1698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c6ec8c900120116474004dc4591d00125bb2324000000228172e91bb1d128e4800028193960000a0400046e2281
noncomputable def c1698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974098380612) c1698tll c1698tlr
noncomputable def c1698trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17470005ba6a3977646974000004538200017114e0a8e58005a5da3965bb23464e5c6ec8d1a3971bb23464e5dd91a5d
noncomputable def c1698trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x174732375b34c9c000162d327323758b5d1c02dd6cd74700004834c9c0016eb93275d91bae5d1d7646eb800008a7483
noncomputable def c1698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98114470) c1698trl c1698trr
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2535531137233) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xc8dc05bdd918dd85bb2e228045000b1b880010000), (unpackWindows 8 3 5 0x72e804c9747264ea397272c0048000), c1698t⟩
theorem c1698tll_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tll.values = true := by
  decide +kernel
theorem c1698tlr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tlr.values = true := by
  decide +kernel
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974098380612) c1698tll c1698tlr (by decide +kernel) c1698tll_closed c1698tlr_closed
theorem c1698trl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trl.values = true := by
  decide +kernel
theorem c1698trr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trr.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98114470) c1698trl c1698trr (by decide +kernel) c1698trl_closed c1698trr_closed
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2535531137233) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 831855287
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cb00f2cc334f0cdfc33700310c0c7c00c00000c00c000c430cd
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3f0fcc33f3ccfcc03f3c0fcf00fef03c800fec00ccc3f3
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
