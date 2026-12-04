import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c1598M : Machine 4 := unpackMachine4 14154247457
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3338fc2c0380030f0b0f1000bc3100c0c3c03c73c2
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 14282247457
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3338fc2c0380030f0b0f1000bc3100c0c3c03c73c2
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 14346247457
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3338fc2c0380030f0b0f1000bc3100c0c3c03c73c2
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 14474247457
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08cf100083c2f0c40f100c303030f30f1
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcf3800303fccce003b00e03383ce
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 14602247457
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff000c0ffc03b3c23f08ccec00b0f1000bc3100c0c3c03c43c2
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 14858247457
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c3c40020f0bc3100c0c3c30c40f1
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03303ff0ce003b00e0338cce
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 14922247457
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fccce3f0b00e00cc3c20008c0203c403030f3c31c3c73c2
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 14986247457
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc200083c2cf080f100c0c3cf0c70f1
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303fc033c038ccef338c33
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 15178247457
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3338fc2c0380330f0b0f1000bc3100c0c3c03c73c2
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 14093479457
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03fcccecf08fc200ff0cdc3c40cdf0c403030c0c3c03c43c2
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 14093559457
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f103f70fd30f3c3100c0c30f0c00f1
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ff0fc0ff333bccecf08fc2ff0b03f
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 14099847457
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf10f3c4f031003c430f100cf00f3c000c00f300c0f03f3c
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc0fce0ff3800ff00f0830ce3cfc43ff13ffc403ce
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 2) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 14103071457
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff00380c20f08cce0c37c3103c4c3c00c0c3000c40cd
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 14234247457
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc030e0c3380303003c40c02000c0303c3c0c403c2
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 14490247457
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f13f3c4ff313f0c4f331003c4333c0fcf0303c000c00c300f0f0f031
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc03030cf383fce03c0c0f0e0c33803c23ffc40c0200c383cce
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 2) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 14618247457
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc030e0c3380303003c40c02000c0303c3c0c403c2
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 14682247457
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc4fff13c3c4ff31003c4fcf13f0c43f3c3c0c43c3c000c0303c0ccf0f331
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc03030000c0c0303c0c3cce0cf380f0e00f08030e0c3383fce
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 15194247457
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f13ffc4f0f1033c4fcf10fcf0f031000c0303c0ccf000f1
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc033303ccc00ff0c33833ce00f08030e03c383fce
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 2) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 15322247457
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300803c23f3c4f3f13ffc4f031003c4333c000c0303c0fcf0f0f1
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff033fc0cf300fcc0ff30ff38033303c3830ce0cf380f33
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 2) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 14109463457
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc03f0cfc3c20f340c2333800df0c40f130f003030c0cf000c40cd
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 14109479457
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c2333833ff0c40f100c0cf030f03cd
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 14109495457
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c7cf13ff3c31fcc4c3c3cf0cf000c03303fc0cfc
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccce3f3833f0f37fcdf037f0df3343c2
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 14109503457
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c433100c7c31fcc4cfc30f0f3c33c003030c0f303fc0ffc
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fcfce0f08cce00fffcdf3343cdfc34c0df034f0d03340c2
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 14109535457
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f0f4cfcf3f3c31f3c0c3c00c3c3033c3c3c
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f03ffcce0cfcf3ffff43c2f3f43fd3ff4cce
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 14109543457
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4c3c00c0cf0f3c3c31
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0cfcf3ffcfccce3ff7ffd0f0bcce
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 14109551457
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c2333833ff0c40f100c0cf030f03fd
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 14109559457
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf0c40f10ff4c3c00c0cf0f3c3c3c
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33fc33f0f08ccef338f3f
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 14109575457
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f0ffcf0c4ff000c0cf00fc0c3c
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333833f03ffffdf0f7cfd0ff43c2
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 14109583457
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c43f130f0cfc00c0cf03fc0ffc
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333833f03ffffdf3f43fd3ff43c2
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 14109591457
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3ff3c3103c4c3c00c0cf03fc0cfc
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fccce0ff7ffd0f08fce
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 14115847457
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08cfef3fbc3100c0c3cf0f00f1
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 14119111457
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e33f80f100c0c3cf0c7c0d
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 14119199457
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33fbcfe03fc0f1f0f7c3c00c0c3cf0c43c2
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 14186247457
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff00303fccfeff0bc3ef3fb3c2f0083c203c403030f3c31c3c4fc2
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 14314247457
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2000bc020f080f100c0c3cf0c70f1
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303ffcfeff0bc3e33f8003
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 14378247457
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0bc020f080f100c0c3cf0c70f1
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303ffcfeff0bc3e33f8003
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 14570247457
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c0ff33fbc3e03fbcfe0f080f1f008c3100c0c3cf0c4c3e
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 14634247457
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0fff0f8cfef3f8c02f00bc3100c0c3c03c43c2
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 14890247457
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bc020f0b3c2f0c40f100c0c3c30c70f1
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff3fb03303ff0fe30fbc3e03f8cfe
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 14954247457
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c02f0080f100c0c3cf0c70f1
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fccfe3f0bfc2f0fbcfe
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 15018247457
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f0083c2cf080f100c0c3cf0c70f1
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff033f0f8cfef3f8c33
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 15210247457
noncomputable def c1639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffffec0cc3fe33fbcfe3ff83c2f3c7c0203c403030f3c3133c7c3e
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  decide +kernel
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 14125479457
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f103370cd30f3c3100c0c30f0c00f1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff03ff0fc0ff33fbcfecf08fc2ff0803f
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 14125559457
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fc0ff0f08cfef3f80f133f4c3c00c3c30f0c7cfd
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 14125599457
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3df0f0cfc00c3c3030f3cfc
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0f08cfef3f8cff
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 14131871457
noncomputable def c1643tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x34d2006eb80069ed6b4d401a608ad35006e8011ae001a60daeac0069ef6bab000000000600069800048c000c08aeac000300afecc
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x34d3bdaf0b4069837562501a7bdd5894d34836bc2d0000000ca040002d75b9934d3bdeeb800036d6baf834d20000a040004575b99
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907449711328) c1643tll c1643tlr
noncomputable def c1643trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a71bdef6b806980057a69a70006f6ba69c037bdae00000194c080002eb730201ba00170f40036d75f4d000c08d59d4ddc0000896
noncomputable def c1643trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x345759df34d9bded7580030003997000cb5d677cd36001b5d601bc0dad75806f6f6b5d601980045758d36037b5d6
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2653216050630) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 907446131757) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f7b06f6006e2baad750023bdac1b5822bdad600140018000), (unpackWindows 5 3 5 0xdd01a669a40030000), c1643t⟩
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tll.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlr.values = true := by
  decide +kernel
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907449711328) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trl.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trr.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2653216050630) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 907446131757) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 14131879457
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf0c40f1c3c43fc00c0c3030f33fc
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fcfc233343c2cf08cfe
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 14131911457
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0d0fc7ff103c7c31fcc7cf10ff00fc33f0c3c00c00f03cf0ffc
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3ff80ff3cf8c3e0cf8cfe0f08fcdff34ccd3c37f0df33403e
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 14131959457
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3fbc3f0f08cfdf3f4cfef0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 14131999457
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f0f4ffcfff3c3133f3cfc00c0c3cf0f03fc
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff3f80fff3f43c233f8cff
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 14135079457
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c233f80f100c0c3cf0c43cd
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 14135151457
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c233f80f100c0c3cf0c43fd
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 14135159457
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3f83c233f80ff3ff40f10ff7c3c00c0c3cf0c7ffd
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 14138311457
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f037f3103c7cf133f0ffc00c0c3c3cf3c31
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfe0ff8ffe30f8f3ef337fcd0f080fe
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 14138399457
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7ffdf0c40f1f0f7cfc3ff3c3c00c0c3c33f3ffc
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffe33fbcfe0ff80ff
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 14141463457
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30b0cd030bc0dc3c400d0337c3100c703133f003030c0c3cf3f00f1
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3fff3fbfc233fb3c2f3083c23f0803f
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 14141495457
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c233f80fff0c40f100c0c3c33f3c0d
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 14141503457
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c433100c7c31fcc4cfc30f0f3c33c003030c0f303fc0ffc
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33f03fcffe0f08cfe00fffcdf3343cdfc34c0df034f0d03340c2
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 14141511457
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3c230f8cfef0c40f100c0c3c33f3c0d
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 14141535457
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfef3f43c233f80ff
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 14141543457
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03fccfef3f83fff0f7c3103c4cfc00c0c3cf3f03c2
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 14141575457
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c233f80fff0c40f100c0c3c33f3c3d
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 14141583457
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f10fc4ffc00c0c3c33f3c31
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfe03ffffdf3f43fd3ff43c2
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 14141591457
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c233f80fff0c40f100c0c3c33f3c3d
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 14141599457
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c0c3cf0f3cfc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe03ffcff
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 14144647477
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f0bfc2c00fc020f080f100c0c3cc3c73c2
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 14208655477
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f103370cd30f003100c0c3000f00f1
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff00300fc0ffcf08fc2030b0c20f0bfc2
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 14208663477
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00800d03370cd00c40f100c0c3030f30f1
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcfc2c3083c2cf0bfc2
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 14208679477
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c40cdc33403100c0c3030f00f1
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcfc2c3083c2cf0bfc2
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 14208711477
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0b302c00b0cd000bc0200340f1c3c4c3c00c0c3000c40cd
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc30f003030c03fff0b3c23f0b0c2fc080c20f08003
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 14208719477
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080cdc337c0200c40f100c0c3030f30f1
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcf03fc0c03fc00c303cf08fc2ff0b303
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 14208735477
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c40fdc3f403100c0c3030f00f1
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcfc2c3083c2cf0bfc2
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 14208759477
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c0203f70fd33f403103c7c3000c0c3030f30f1
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc03f30ffc3f3f0bfc2c3083c2cf0b003
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 14208791477
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c40fdc3f403100c0c3030f00f1
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00c03f03fcfc2c3083c2cf0bfc2
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 14208799477
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080fdc3f7c0200c40f100c0c3030f30f1
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc3ff0c03fc00c3c3cf08fc2ff0b3c3
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 14272647477
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff000cfc2ff0b0030f08002f0080f100c0c3cc3c73c2
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 14336647477
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc0033f0bfc2c00fc020f080f100c0c3cc3c73c2
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 14464655477
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd00f303c00c0c30f0c0c3c
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fffc2c00c0ff0f0b3c2f334c02f008fc2
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 14464663477
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd003700d033403103c7c3000c0c3030f30f1
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fffc2c00c03f0f0b3c2f0080c2c308fc2
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 14464679477
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd30f00f100c0c30f0c30f1
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fffc20f0b3c23f0b003
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 14464695477
noncomputable def c1678tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6d833cbd001a3cbb9770d15e67cbd0345739f2f4006dce7cbd001b799f2f437468000ca0000c8bbb710d158008b9800000000600068800058c0001cbbae6000372eedc4
noncomputable def c1678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a33e5dcb62ba4e73e350000000ca040005dd728101a2045dcb774683339f05d1a00667c3746e6739f0dd1b39ce7c1746e6739f05d1a0cce7c374680199f0
noncomputable def c1678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599554927088) c1678tll c1678tlr
noncomputable def c1678trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b6045e8e8d15cf97a3a34560000c0800000653020000eb94c08dba0019e35000d3e5ddb62ba0333e358ae999cf8d4dba6673e3536e80ccf8d4003679776d
noncomputable def c1678trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ae80cf1b7cdba033c6df36e939f1b7e2ba667c6df36e999f1b7c0035dd789736e80021b7e2b3000040334579e5e8e806de797a3a000c000e25e2ba4e7c6df
noncomputable def c1678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29477141050) c1678trl c1678trr
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 943364455989) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xcf333e4e7c00339e5e7cbddd7022e0ccf339ce73e5dc00200018000), (unpackWindows 7 3 5 0x36cdba457401a268ac0030000), c1678t⟩
theorem c1678tll_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tll.values = true := by
  decide +kernel
theorem c1678tlr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tlr.values = true := by
  decide +kernel
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599554927088) c1678tll c1678tlr (by decide +kernel) c1678tll_closed c1678tlr_closed
theorem c1678trl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trl.values = true := by
  decide +kernel
theorem c1678trr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trr.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29477141050) c1678trl c1678trr (by decide +kernel) c1678trl_closed c1678trr_closed
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 943364455989) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 14464703477
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x118daa64067811362d0000000ca040004d96a990000c8daa64067cd918d8019ec8c6360cf5800899800000000600067800058c019e89b2360067c6318d8
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc8d9f5c00346367d77acc000100c0030003797000d3659f5c00000653020000cb54c080034631b3d000d3646cf40033231b3d33d60000c0800046d5302
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 841403197) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d991b4d96022718c5918cd9144d800200018000), (unpackWindows 4 3 5 0x19e67ac0030000), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 841403197) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 14464719477
noncomputable def c1680tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf00c3c330f00f3c0fc30000c0f030030c0ff30
noncomputable def c1680tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd003c430cdcc3343f3ccc0f03c3ccf0f33f3c
noncomputable def c1680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c1680tll c1680tlr
noncomputable def c1680trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0300f08f3c2f000cfc0200f37c3cd3c008ff02
noncomputable def c1680trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccff003ffc0ff033fc033ff3c0cff03f0f0fc33f
noncomputable def c1680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c1680trl c1680trr
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 5 3 2 0xfcc3f00), c1680t⟩
theorem c1680tll_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tll.values = true := by
  decide +kernel
theorem c1680tlr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tlr.values = true := by
  decide +kernel
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c1680tll c1680tlr (by decide +kernel) c1680tll_closed c1680tlr_closed
theorem c1680trl_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trl.values = true := by
  decide +kernel
theorem c1680trr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680trr.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c1680trl c1680trr (by decide +kernel) c1680trl_closed c1680trr_closed
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 14464735477
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300303ffc0233f7cfd0f0bc3c03c7c3000c0c3030f00fd
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 14464759477
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc0ffc00fc020f08c3f33f40f103f7c3000c0c3030f3cfd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 14531847477
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080f1c3c4c0230f0c3100c003cc0f3c31
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ffccec00c0ff033b0cecf08fc2ff08cce
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 14563847477
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300303fccfe0f080fef3fbc3103c7c3c00c0c3c30c7c02
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 14570247477
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c0ff33fbc3e03fbcfe0f080f1f008c3100c0c3cf0c4c3e
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 14579847477
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c4ffcfff0c3133f3cfc00c03f030f03fc
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffefffb00303f8cfef0083c2f0fbcfe
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 14586247477
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f0c40f1f008ffc00c0c3c33f0c31
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffffb00303fc3fe03f8cfef3f8ffe
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 14589447477
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00200f0800f13c0c7f0313c00830fc3c3f0f03c000c0303cfc0f3f0fc
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03ff3c3fff0ff0cfffc003003fcf0fefc0f830fefc3f830ff
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 14592647477
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c2c00cc0200c0c3c03c7c02
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 14656655477
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd300b0cdc3c40cd333703c30f3c3000c0c3000f00f1
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcc3f00ff03ff0ff003300cfc20f0b3c2ff0bc03
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 14656663477
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337c02c33700d0334ccdc3c403103c7c3000c0c3030f000d
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30fc03fc0ffc3f300ffc2c00f3c2c3083c23f0bc03
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1691t⟩
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  decide +kernel
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 14656679477
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0083c2c334ccdf3340f1c3c7c3000c0c3030f00cd
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03f30ffc3f300fc033f0bfc2c00c03f
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 14656695477
noncomputable def c1693tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x19381938b6419344000875a0019f755819580067d5560656064cb755819580067c07606560000681939f4c0001887607d300000819399180000000000c00019300000b0c7d6340000748064cb55581958
noncomputable def c1693tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x67d6555560354cb59d55580d4019356064e2d0000000031404000064e645014cb59555580d5f58d01d555802d634001d5601f58d755555807d63555555600b58d755555802d63407555601f58d00075580
noncomputable def c1693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 199618626672000) c1693tll c1693tlr
noncomputable def c1693trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x64cb7606563a0067dd81958e864cb5606563a0000000c518080000399146020067d581958e8000656064e7d00019d81939f467d6000760354cb58075580d467d601d560350064c021d811464cb00000602
noncomputable def c1693trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x19f580760359c67d600020d774cb59d560359c67d675580d674cb580760359c01930086912f4cb595560359c000664e653174cb180000200c00060000d3171932c0008686c67d655580d67
noncomputable def c1693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1782420297346) c1693trl c1693trr
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 114170789191733) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x76075581556000874001d76065581964e6407557555555558193800080000c0000), (unpackWindows 7 3 6 0x19f19f5932d60064c64cb000180000), c1693t⟩
theorem c1693tll_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tll.values = true := by
  decide +kernel
theorem c1693tlr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlr.values = true := by
  decide +kernel
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 199618626672000) c1693tll c1693tlr (by decide +kernel) c1693tll_closed c1693tlr_closed
theorem c1693trl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trl.values = true := by
  decide +kernel
theorem c1693trr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trr.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1782420297346) c1693trl c1693trr (by decide +kernel) c1693trl_closed c1693trr_closed
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 114170789191733) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 14656703477
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x678117c35000d18c70f400062389990000000ca04000463899900017c62664067e2318e0019f7c46380cf68008bd000000000600067800058c019f18c6380067a2f88e0
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x362387cf000d7c61f3c06781146af000c000de5ccf58008a1b000d18e1f3c000471330200018c4cc08cf58000302000d7c470f400322f8c3d00000194c09eb30000403
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 908270653) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17c6117c62388c70045ef88e2318c6200200018000), (unpackWindows 4 3 5 0x19e67ac0030000), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 908270653) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 14656719477
noncomputable def c1695tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303c0f0f03cf0cf3c0303c3fcc030f0000c0f0303f0c330f0
noncomputable def c1695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0023f00b3ccd00f37c3cd0c33730cd0fcf33f3c003c43ccd
noncomputable def c1695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212028) c1695tll c1695tlr
noncomputable def c1695trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf033fc0fcc033f00c0f03f000cf00300f08f3c20000c0c03
noncomputable def c1695trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33fc00fff03fc0cffcf0fc033f0c0ff303f0f0ffc33f
noncomputable def c1695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246723) c1695trl c1695trr
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65282) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 5 3 2 0xfcc3f00), c1695t⟩
theorem c1695tll_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tll.values = true := by
  decide +kernel
theorem c1695tlr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tlr.values = true := by
  decide +kernel
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212028) c1695tll c1695tlr (by decide +kernel) c1695tll_closed c1695tlr_closed
theorem c1695trl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trl.values = true := by
  decide +kernel
theorem c1695trr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trr.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246723) c1695trl c1695trr (by decide +kernel) c1695trl_closed c1695trr_closed
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65282) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 14656735477
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c40fd33f4c3c00c0c30f0c3c3c
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ff0ffc030f0b003300c03f
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 14656759477
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4c3c00c0c30f0c00f1
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ff0ffc030f0b003300c03f
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 14784655477
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10334c3c00c0c3000f00f1
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcfc2f0083c2cf0bfc2
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 14784663477
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00800d03370cd00c40f100c0c3030f30f1
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cc03f03fcfc2c3083c2cf0bfc2
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 14784679477
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc03f03fffc2cf08fc2c0cfc0203370cd03c403030c0c3cc3c43c2
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 14784695477
noncomputable def c1701tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b739f2f4000372eedc401b639f2f40d15ce7cbd00001cbbae60d158078b9800000000601664800018001a2000163000362eedc4
noncomputable def c1701tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8acc000f097746ce739f00000000ca040005dd72815d1a39ce7c37468e739f0dd1a000e78174680739f0dd1a01ce7c1746ce739f0
noncomputable def c1701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28172019164) c1701tll c1701tlr
noncomputable def c1701trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xeb94c080034f9776d34560000c08000006530236e839cf8d62ba4e73e3501a33e5dcb4dba0073e358ae839cf8d4dba4e73e35
noncomputable def c1701trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x36e939f1b7e2ba0e7c6df36e839f1b7e2ba4e7c6df000c000e25c0035dd789734573e5e8e806dcf97a3a8acc000120cdba00786df
noncomputable def c1701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29409507898) c1701trl c1701trr
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067329837) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf839f003c4f971e2f775e7398e7300e7cbb80018000), (unpackWindows 8 3 5 0x1b66dd22ba00d1345715980030000), c1701t⟩
theorem c1701tll_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tll.values = true := by
  decide +kernel
theorem c1701tlr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tlr.values = true := by
  decide +kernel
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28172019164) c1701tll c1701tlr (by decide +kernel) c1701tll_closed c1701tlr_closed
theorem c1701trl_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701trl.values = true := by
  decide +kernel
theorem c1701trr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701trr.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29409507898) c1701trl c1701trr (by decide +kernel) c1701trl_closed c1701trr_closed
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067329837) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 14784711477
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cdf00830203c70f100c0c3030f00cd
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ff3f0bfc2fc083c2cf0b033
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 14784719477
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0334fff00c0f000f10cfc0f3f0000c33030fc3c03ff0
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0f3303cfc3f3f00f0bc03303f343fcd3c008f333
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 14784735477
noncomputable def c1704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff3f083c2cf0bfc2c3f70f103f4c3c00c0c3003c7c02
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1704t⟩
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  decide +kernel
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 14784759477
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd30f00f100c0c30f0c30f1
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ffc3f03fffc20f0b3c23f0b033
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 14784791477
noncomputable def c1706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff3f083c2cf0bfc2c3f70f103f4c3c00c0c3003c7c02
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1706t⟩
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  decide +kernel
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 14851847477
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0f13008c3100c003c30f00f1
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fc0cecf08fc2ff0b0ce
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 14858247477
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2000bc020f080f100c0c3c30c70f1
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303ff0ceff0800e0338033
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 14883847477
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff03f8fc2ff0b0fe0f0b0f1f008c3100c0c3c03c73c2
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 14890247477
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fc0feff08c3ec3fb3c2f0083c203c403030f0c31c3c4fc2
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 14906247477
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0cc0ff03f8fc2ff0b0fe0f0b0f1f008c3100c0c3c03c73c2
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 14912647477
noncomputable def c1712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fffc2cf08fc2c0ccc02f0080f100c0c3cc3c43c2
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1712t⟩
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  decide +kernel
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 14976647477
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30cffc2c0cfc33cf0bc020f080f100c0c3cc3c4fc2
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 15104663477
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf340cdc3c400dc334c3c00c4cf000c0c30f3c00f1
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffff0b03300fc3c2cf080c2ff37c02c308fc2
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 15104679477
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdc3c43cdcf34c3c00c0cf0f3c00f1
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcfc2f0083c2cf0bfc2
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 15104695477
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303ffc033003fc33c23c00803c2ccf0833cd33cf000f1cc0f000303c3c0303c03cf333cd
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 15104703477
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x118daa64067813362d0000000ca040004d96a990000c8daa64067cd918d8019ec8c6360cf5800999800000000600067800058c019e99b2360067c6318d8
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc8d9f5c00346367d77acc000120c0030003797000d3659f5c00000653020000cb54c080034631b3d000d3646cf40033231b3d33d60000c0800046d5302
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 845597501) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d991b4d96026718c5918cd914cd800240018000), (unpackWindows 4 3 5 0x19e67ac0030000), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 845597501) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 15104759477
noncomputable def c1718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff0f0bffdf00b0330ff7c3c03c7cf000c0cf030f0ffd
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  decide +kernel
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 15171847477
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f0b0f133c7cf103f30fc00c303030f00f1
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fffcec0cc0ff0f3b3ce3f0bfc23038fce
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 15178247477
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08002f0083c2c3c4cf100c0c3c03c7cf1
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fffce00cf0330f3b3ce00380cec338fce
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 15181447477
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2f3c7c020f0b0f100c0c3c03c4cf1
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcfceff083cecf3bfce
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 15187847477
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303ffc033003fc33ce0cf0b33c2ccf38f002003c4f0f103cf000300c0f3303c33cf003c2
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 15194247477
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3008fc02033c4fcf13c00b3f3c003c7303c000c0303c0fcf0f0f1
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ffccfff3ccc00fff03ff33cef00cfcf0e3cf080f0e0cf380f33
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 15210247477
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfffffb0330ff8cfef3f8ffe0f0bcf1f0080f100c0c3c33c7c3e
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 15213447477
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfffff83fe3ffb033f008cf1f3c7c3c00c0c3c03c43c2
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 15219847477
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffefffb03333fbcfef0083c2f0f83fe
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 15226247477
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233c7cf1f008ffc00c0c3c33f00f1
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03303fcffe33fbcfe0ffbffe
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 15229447477
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020f0bcf103c4cf10fc7cfc3ff3c3c00c0c3c33f3ffc
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fff0330fccffef3f83fefff80ff
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 15232655477
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080cdc334c0230f00f100c0c3000f30f1
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0cf03f03fcfc2f3083c2cf0bfc2
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 15232663477
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02030800d03370cd00c40f100c0c3030f30f1
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff03300ff03fcf08fc2330bcc20f0bfc2
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 15232679477
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203370cdf0080f100c0c3030f30f1
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03fffc20f0b3c23f0b033
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
