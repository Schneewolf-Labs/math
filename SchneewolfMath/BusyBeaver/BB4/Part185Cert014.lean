import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c1720M : Machine 4 := unpackMachine4 16675519457
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f130f40fc00c3c30f0f3c31
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcfe0f08c3e33f80ff
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 16701119457
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 18112319457
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffff0b3c23f0bc03c00b0f130f70fc00c00fc03c43c2
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 18176319457
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3f03ff003ff08003f00f3c230f43c203c403003f30fcc3c4fc2
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 18368319457
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c43c2
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 18496319457
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c43c2
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 18624319457
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cfdf3f40f100c3c3003f0c3d
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 18816319457
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3330fcc3d00c00fc03c43c2
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 18944319457
noncomputable def c1728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0fff0f40f130f4cfc00c00fcf3f03c2
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1728t⟩
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  decide +kernel
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 19008319457
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc33f3f43c230f403003f00f133f4c3f
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 19136319457
noncomputable def c1730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ff0fc0ff30f43c200c00fc03c7c33
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  decide +kernel
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 20480319457
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33f4ffd0f080f10fc40fc00c03f00ff0c3d
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 21760319457
noncomputable def c1732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccfd3ff43c203c43f100c00fc0ff0c3d
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1732t⟩
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  decide +kernel
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 23040319457
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf080ff03c403003f0c3d
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 24384319457
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 24448319457
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c20f0cc3d00c00fc03c40fd
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 24576319457
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 24704319457
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c233f4ffd0f0c0f130f40fc00c03300ff0f3d
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 24832319457
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0c08cfd3ff43c20fc43fc03c43f000c00f003f0c3d
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 24896319457
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0c0c3c2000c3c333f4c3d3cf43fc00c00fc03c4ffd
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 25024319457
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4c3df0f43fc00c00fc33f0ffc
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f33ff7ffd0f080ff
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 25088319457
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0f083f303c4c3d00c00fc0ff0cfd
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 25216319457
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0f083f333fcc3d33f43fc00c00fc03c4ffd
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 25344319457
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3c233f4ffd0fcc0f10fc40fc00c03f00ff0c3d
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 25408319457
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3ff43c20fcc3f130f43fc00c00fc03c4cfd
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 25472319457
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0f083f303c4c3d00c00fc0ff0cfd
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 25536319457
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffd0f083f303c4c3d00c00fc0ff0cfd
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 1286599477
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3030c0f30fc
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30383cecf3b3c23008cc20f08fc2
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 2566599477
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1c0f00fc00c303000f30fc
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce003cfc230383ce33083c230080c2c30b3c2
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 3846599477
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30383cecf3b3c23008cc20f08fc2
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 7686599477
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3030c0f30fc
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30383cecf3b3c23008cc20f08fc2
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 8966599477
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4031c0c40f1c0f00fc00c303000f30fc
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce003cfc230383ce33083c230080c2c30b3c2
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 10246599477
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e0f3b3ce0f0b3c2c008c023308fc2
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 14086599477
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f1c0f00fc00c303030c30fc
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e0f3b3ce0f0b3c2c334c023308fc2
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 16646599477
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3030c0f30fc
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30383cecf3b3c23008cc20f08fc2
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 21766599477
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3030c0f30fc
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30383cecf3b3c23008cc20f08fc2
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 23046599477
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1033703103c70f1c0f00fc00c303000f30fc
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e0f3b3ce0f0b3c2030b0c23308fc2
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 390639477
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f003cc0f333cccc30f000c303030c33f0
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034cf1cfc4ff1ccc40f10ff33fcc0c70f1
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c2cf34c0203370cd0f34f02
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0f3ce3c38cce0f38fce
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 454639477
noncomputable def c1758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff00fc0cf333cc3f33f000f333000c3030c3c303c
noncomputable def c1758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3730d3fc400dc0370f133c7331c0c4c3103c73f1
noncomputable def c1758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1758tll c1758tlr
noncomputable def c1758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f08c0e33083c2cf08f02030b3cdc3343cd300b0c2
noncomputable def c1758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03c00cc030c0f3ce3f38cce033b0ce0f38003
noncomputable def c1758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1758trl c1758trr
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1758t⟩
theorem c1758tll_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tll.values = true := by
  decide +kernel
theorem c1758tlr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tlr.values = true := by
  decide +kernel
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1758tll c1758tlr (by decide +kernel) c1758tll_closed c1758tlr_closed
theorem c1758trl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trl.values = true := by
  decide +kernel
theorem c1758trr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758trr.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1758trl c1758trr (by decide +kernel) c1758trl_closed c1758trr_closed
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 1030639477
noncomputable def c1759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c0f333c03c30f000c3030ccc0cf0
noncomputable def c1759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf10fc73f1ccc40f10ff33fcc0c70f1
noncomputable def c1759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1759tll c1759tlr
noncomputable def c1759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08f0233083c20f373cdcc340cdc334c02
noncomputable def c1759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf3330f3b3ce3038f0e3338fce
noncomputable def c1759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1759trl c1759trr
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1759t⟩
theorem c1759tll_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tll.values = true := by
  decide +kernel
theorem c1759tlr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tlr.values = true := by
  decide +kernel
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1759tll c1759tlr (by decide +kernel) c1759tll_closed c1759tlr_closed
theorem c1759trl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trl.values = true := by
  decide +kernel
theorem c1759trr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759trr.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1759trl c1759trr (by decide +kernel) c1759trl_closed c1759trr_closed
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 1094639477
noncomputable def c1760tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff333c03f30fcc3c33f000c3030ccc303c
noncomputable def c1760tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330dcfc4ff1c0370f1c0c733103c4cf1
noncomputable def c1760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1760tll c1760tlr
noncomputable def c1760trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc233083c2cf08c02c3343cdcf34f02
noncomputable def c1760trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccf3ce3c38cce0f38fce
noncomputable def c1760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1760trl c1760trr
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1760t⟩
theorem c1760tll_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tll.values = true := by
  decide +kernel
theorem c1760tlr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tlr.values = true := by
  decide +kernel
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1760tll c1760tlr (by decide +kernel) c1760tll_closed c1760tlr_closed
theorem c1760trl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760trl.values = true := by
  decide +kernel
theorem c1760trr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760trr.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1760trl c1760trr (by decide +kernel) c1760trl_closed c1760trr_closed
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 1286679477
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3030c0f30fc
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30383cecf3b3c23008cc20f08fc2
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 2566679477
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3030c0f30fc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30383cecf3b3c23008cc20f08fc2
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 3846679477
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30383cecf3b3c23008cc20f08fc2
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 7686679477
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f1c0f00fc00c303000f30fc
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30383cecf3b3c23008cc20f08fc2
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 10246679477
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c40fdc0c40f1c3c40fcc3f003c00c3030c0f0031
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38c0fc038c0e0f3b3c23f08cc2030b0c20f0800e
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 14086679477
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdf3c70f133c40fdc0c40fcc3f3c3000c3030c0f00f1
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f3f383cecf3bfceff0b3c23f0bcc23008cc20f08c0e
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 16646679477
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd300bcf1c3c4cf103f70fcc0c703c00c303003f00f1
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff38c3f0f3b3ce3f38fc2ff083c2330bcc2cf08c0e
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 20486679477
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c40fc00c3030c0f30fc
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30383cecf3b3c23008cc20f08fc2
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 21766679477
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c4cf103f30fc00c3030c0f3031
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30383cecf3b3c23008cc20f08fc2
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 390719477
noncomputable def c1770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf33f0c0f033cccc0f3000c30300cc30f0
noncomputable def c1770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f133c73f1c0c7331c3f03fccff00f1
noncomputable def c1770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1770tll c1770tlr
noncomputable def c1770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08f0233083c20ff73fdccf40fdc3f4c02
noncomputable def c1770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c30f3b3ce3038f0e3338fce
noncomputable def c1770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1770trl c1770trr
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1770t⟩
theorem c1770tll_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tll.values = true := by
  decide +kernel
theorem c1770tlr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tlr.values = true := by
  decide +kernel
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1770tll c1770tlr (by decide +kernel) c1770tll_closed c1770tlr_closed
theorem c1770trl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trl.values = true := by
  decide +kernel
theorem c1770trr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770trr.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1770trl c1770trr (by decide +kernel) c1770trl_closed c1770trr_closed
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 454719477
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff00fc0cf333cc3f33f000f333000c3030c3c303c
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf733d3fc403dc0f70f133c4f310cc733103c73f1
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f08c0e33083c2cf08f02030b3fdc3f43fd300b0c2
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3c30ccc30f0f3ce3f38cce033b0ce0f380c3
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 1030719477
noncomputable def c1772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f00fcc3f33f000c30300fc0ff0
noncomputable def c1772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f73f13fc4cf1c0c40f1c3c43f1
noncomputable def c1772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1772tll c1772tlr
noncomputable def c1772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf08c02c3f43fdcff4cc2
noncomputable def c1772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfccfce33383cecf38cf3
noncomputable def c1772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1772trl c1772trr
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1772t⟩
theorem c1772tll_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tll.values = true := by
  decide +kernel
theorem c1772tlr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tlr.values = true := by
  decide +kernel
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1772tll c1772tlr (by decide +kernel) c1772tll_closed c1772tlr_closed
theorem c1772trl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trl.values = true := by
  decide +kernel
theorem c1772trr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trr.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1772trl c1772trr (by decide +kernel) c1772trl_closed c1772trr_closed
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 1094719477
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4ff1c0f43f1c3c4cf1cfc70310ff33fc03f0030c0c303cc3f00f1
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfccfce0f3b3ce33ccc0ecf08fc233083fdcff4c020f08cce
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 76967477
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f3c23f08c0e03c70f100c00fcc3f03c2
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 1420967477
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f1c3c4cf103f30fc00c303000f0031
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f3b3cec00cfc2c3083c2cf08c0e
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 3980967477
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0203080f1c3c4cf103f30fc00c303000f0031
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ce000f0030038c0e0f0b3c23f083ce
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 5260967477
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0203080f1c3c4cf103f30fc00c303000f0031
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c003c00c00f30383ce0f0b3c23f0b3ce
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 9100967477
noncomputable def c1778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fcc0cf0c33c003f0c03c000c0c030c00f0033c
noncomputable def c1778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00830f1cc3c400f100cc7033130cc700f1
noncomputable def c1778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1778tll c1778tlr
noncomputable def c1778trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c2333083cc2cf3080cc23030830c2cc30b0cc2
noncomputable def c1778trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033cc0030033f03ce30f08300e00f38c3ce
noncomputable def c1778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c1778trl c1778trr
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1778t⟩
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
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c1778trl c1778trr (by decide +kernel) c1778trl_closed c1778trr_closed
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 2) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 10380967477
noncomputable def c1779tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fccfc003c03f30f000c303003c03f0
noncomputable def c1779tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020fc73f13fc70f1cff003103c4cf1
noncomputable def c1779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1779tll c1779tlr
noncomputable def c1779trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccecf08fc2303b0c2cc08f0203083c2
noncomputable def c1779trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00fcf38fcec00c0cf
noncomputable def c1779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1779trl c1779trr
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1779t⟩
theorem c1779tll_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tll.values = true := by
  decide +kernel
theorem c1779tlr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tlr.values = true := by
  decide +kernel
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1779tll c1779tlr (by decide +kernel) c1779tll_closed c1779tlr_closed
theorem c1779trl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779trl.values = true := by
  decide +kernel
theorem c1779trr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779trr.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1779trl c1779trr (by decide +kernel) c1779trl_closed c1779trr_closed
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 11660967477
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0203080f1c3c4cf103f30fc00c303000f0031
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0030c0f30330383ce0f0b3c23f0b3ce
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 14220967477
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f008cf103c70f1f3c40fcc3f003c00c303030f0031
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fffcecf38fcec00ffc2303b3c2c3083c23f083ce
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 16780967477
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f1c3c4cf103f30fc00c303000f0031
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3b3cec00cfc2c3083c2cf08c0e
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 18060967477
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c230080c233c40f1c3c7cf100c40fcc3f003c00c3030c0f3031
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffc00cfceff3bc030f3bfc2303b3c2f3083c23f0b3ce
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 21900967477
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02cfc4ff133c40f1c3c43f1cff30fc0ff003c00c303003f0031
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcfcec00c0ff0f38c0e333b3c2c3083c23f0b3ce
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 23180967477
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f1c3c4cf103f30fc00c303000f0031
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3b3cec00cfc2c3083c2cf08c0e
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 204967477
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c3c2cf08fc203c70f100c00fcc3f0002
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 268967477
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f3c23f08c0e03c70f100c00fcc3f03c2
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 396991477
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c00e303800303c40cd00c0c3003f03c2
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 397015477
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30cf0e0f08c0ec00c0fc03c433000c0c303cc00cd
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 397039477
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30f0033038f0e0c0c0f10334f3000c0c3003f03c2
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 397071477
noncomputable def c1791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3c230380f100c0c3003f00fd
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  decide +kernel
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 397111477
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3c230380f100c0c3003f00fd
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 397119477
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f0cc00300f0c300e033f403c20fc380cf1033f000f10fcc000300c0c00f30003f000fd
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 2) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 8140967477
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30380cec00c0f100c00fc30c43c2
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 11980967477
noncomputable def c1795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00031030f0cff0000f000fc333c0cf30303c0cc30000c0c03030cc0c3f0
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0800c20f0083ff10c00833020f3c400f10c3c43331030c43c310fcc433f1
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c1795tll c1795tlr
noncomputable def c1795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc3030300c00033000ccc0300f3800ce03338330e0c0383c0e0fc380fce
noncomputable def c1795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf00c3c0f0f0333ccfc30003cccc333c0cc0c330f0c0c0f
noncomputable def c1795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c1795trl c1795trr
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1795t⟩
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tll.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tlr.values = true := by
  decide +kernel
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795trl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trl.values = true := by
  decide +kernel
theorem c1795trr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trr.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c1795trl c1795trr (by decide +kernel) c1795trl_closed c1795trr_closed
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 15820967477
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30380cec00c0f100c00fc30c43c2
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 24780967477
noncomputable def c1797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3331cc0c40331333f0c0fc033f0303133cf0c33c03cf0c03c000c0c03000cf000fc
noncomputable def c1797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0833c20f30b30c20330b3cc2cc00830f1cc3c73f3103cc43f31003c430c2
noncomputable def c1797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1797tll c1797tlr
noncomputable def c1797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3000c00c300f380cce33338c3ce003383f0ecfc38330e0c03b300eccc38c0ce
noncomputable def c1797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ff0cff003fc0f3fc3cff00ff00cfc003fc00fc03c30330cccc330f0f033f
noncomputable def c1797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c1797trl c1797trr
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1797t⟩
theorem c1797tll_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tll.values = true := by
  decide +kernel
theorem c1797tlr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tlr.values = true := by
  decide +kernel
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1797tll c1797tlr (by decide +kernel) c1797tll_closed c1797tlr_closed
theorem c1797trl_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trl.values = true := by
  decide +kernel
theorem c1797trr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797trr.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c1797trl c1797trr (by decide +kernel) c1797trl_closed c1797trr_closed
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 2) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 8204967477
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00833f10ffc430f1033f000f1033c4cff0333c0c3f003cc00030300c00330303c000fc
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3ccfc33330cc3c30033cc00300f380fce0cc383f0200f08300e0fc38c0c3
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 14604967477
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b0f133c7cf103f30fc00c303030f00f1
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfceff3b00330383cecf08fc2ff0b3ce
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 8268967477
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c3c200c00fc03c4c0e
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 9548967477
noncomputable def c1801tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff00fc0cf333cc3f33f000f333000c3030c3c303c
noncomputable def c1801tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c233c4ff13008f3103c4331c0c4c31ccc70f1
noncomputable def c1801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1801tll c1801tlr
noncomputable def c1801trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec00c3cec338ccecf38c0e3c3b3c233083c23f080ce
noncomputable def c1801trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03f0c3cc0cf03cf0c30f
noncomputable def c1801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1801trl c1801trr
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1801t⟩
theorem c1801tll_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tll.values = true := by
  decide +kernel
theorem c1801tlr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tlr.values = true := by
  decide +kernel
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1801tll c1801tlr (by decide +kernel) c1801tll_closed c1801tlr_closed
theorem c1801trl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801trl.values = true := by
  decide +kernel
theorem c1801trr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801trr.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1801trl c1801trr (by decide +kernel) c1801trl_closed c1801trr_closed
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 15948967477
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec00cc0303c43c200c00fc30c4c0e
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 22348967477
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300c3c200c00fc03c4c0e
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 716991477
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303330380333f083c2cf0800e03340f1c3c40fc00c0c30c3f30cd
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 717071477
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf3c2c3f43c23f080f1c3c40fc00c0c30c3f00fd
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 717111477
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf3c2c3f43c23f080f1c3c40fc00c0c30c3f00fd
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 717119477
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc3f0cfc00c0c3003f3cfc
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3303bc0ecf08fc2ff0b033
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 2060967477
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc00f0338fc2303b0ce0f080f1c3c70fc00c00fc30c73c2
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 4620967477
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc33b033303b3c23f080ce00080f1c3c70fc00c00fc30c43c2
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 5900967477
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00cf0330338fc2303b0ce0f080f1c3c70fc00c00fc30c73c2
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 9740967477
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c73002003c4033130cc430f1300c4c33c003f0c03c000c0c03000cf33031
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cc03300f38c3cec003c03c20c0383cc2cc3080cc2cf308c0ce
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 11020967477
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0cec0ccc0ecf08fc2033b002c3c400230c403003f30fc03c43c2
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 12300967477
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00cf0330338fc2303b0ce0f080f1c3c70fc00c00fc30c73c2
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 16140967477
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc03f0338fc2303b0ce0f080f1c3c70fc00c00fc30c73c2
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 17420967477
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f133c4c02c3f0c3100c303003f00f1
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf3b03300ff0ce3f08c0e03383ce
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 18700967477
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c203c70f10f08c3100c00fcc3f3c31
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fccce30380cec33b033
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 22540967477
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc03f0338fc2303b0ce0f080f1c3c70fc00c00fc30c73c2
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 23820967477
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0203080f1c3c4cf103f30fc00c303000f0c31
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc3cecf3b03330380ce0f0b3c23f0b0ce
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 8524967477
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf1cc0080cf10c3c730f10f3c400fc033f00330000c0c03030cc000f1
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccfc333c00cf303ccccf3c033c03ce30f38330e0c03b300eccc38c033
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 14924967477
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b0f133c7cf103f30fc00c303030f00f1
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfceff3b03330383cecf08fc2ff0b3ce
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 908967477
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc0e3f0bfc2c0cf0f10f0b0fc00c00fc03c73c2
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 1036975477
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3c230380f100c0cf003f03cd
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 1037015477
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccc03330fcc300e03f3403c20fc380cf1033f000f10ffc0003003cc030f0003f003cd
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 1037055477
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b0330f08ffdfff4c0e03c4cfcf3f3cf000c0cf003f03fd
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 8780967477
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf08300e033c433f10ffc40cfc003c40f30000c00330003f030f1
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf33fcc00cf0333cc0f3333cc0fce0fc3803ce300ccc3f3
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 12620967477
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc383f0e0ffc403c20c03830f1033c40cfc000c000fc003c433f1
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf33fcc00cf0333cc0f3333cc033303f38c03303cccc3f3
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 15180967477
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020f0b0f133c7cf103f30fc00c303030f00f1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fffcec0cc0ff0f3b3ce3f0bfc23038fce
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 8844967477
noncomputable def c1828tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f000fc303f0c330000c0c03000cc0c03c
noncomputable def c1828tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30b3cf1cc0080cf1003c430f1cc3c43cf1
noncomputable def c1828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c1828tll c1828tlr
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc333f00cf0333cccf3300ccc0f30033c03ce0cc3b330e0c03803c20cf0b33c2cc038c3ce
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1828t⟩
theorem c1828tll_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tll.values = true := by
  decide +kernel
theorem c1828tlr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tlr.values = true := by
  decide +kernel
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c1828tll c1828tlr (by decide +kernel) c1828tll_closed c1828tlr_closed
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 15244967477
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02330bcf1c3c4cf130080fcc3f303c00c303030f00f1
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3f3bfcec0ccc0e0f38fc20f0b3c2ff0b3ce
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 8908967477
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c3ff300f3cc3f3300cc30f333fcc300e033c403c2033f0003003cc000fc003c43f0e
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 10188967477
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff00fc0cf333cc3f33f000f333000c3030c3c303c
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c233c4ff13008f3103c4331c0c4c31ccc70f1
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec0cc3cec338ccecf38c0e3c3b3c233083c23f080ce
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03f3f3c3cccf33fcc30f
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 15308967477
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff30380f10f08cfc00c00fcf3f3c0e
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 22988967477
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0fc4ff10f080f100c00fc0ff0cf1
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffccf30f38fcec0cf03f
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 19367477
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c40c3c003f00cfc30fc0cff0000c0c03003cc0003c
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfce0c0383f0e00f383f02033c43ff10c00803c2
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 150599477
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x650e6c9e1000c00214f60fa000853d0000000ca04cab0000281a2ac0000a05587800399901a039b1f30003000379483e8000df30cac0000794000000006030f30000180a2b00001e51f480e6c7cc
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1940002c8df450000b2301940017168cac007363ea2b001cd8f9f450005c5a341e01ce8c80034d9382a83e9364e0a8067800040e561e0000c0800000653027d1e000103a9078073a32
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2148840950241) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe639b00018000), (unpackWindows 12 3 5 0xa2b065620fa3e9001a0ac3e9079a0f7d1403280030000), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2148840950241) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 278599477
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403003f000d
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 406599477
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403003f000d
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 598599477
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403003f000d
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 790599477
noncomputable def c1839tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcfb00037cc33e802e9f128fa00ba7c4b3e802e9f10003000379400000000602cf30000180a3ec0001e5000a00ba7c4
noncomputable def c1839tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb2b20000a06cfb326c7cc32b20000a04003326c7cc000c39b1f30cfb0e6c7ccb3ec39b1f30cfb326c7cc
noncomputable def c1839tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3091034290124) c1839tlll c1839tllr
noncomputable def c1839tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33ec00214f6cfb00ba8a9000c00214f4cfb00ba8a97d9e000e664000326c999000c02ea2a68fb00ba8a9
noncomputable def c1839tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x51e39b2765f67b26c9d1019e39b2764147b26c9d1b3ec00214f4000326c9d1019ec9b2745f47b26c9d1
noncomputable def c1839tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2816156403005) c1839tlrl c1839tlrr
noncomputable def c1839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1839tll c1839tlr
noncomputable def c1839trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67800040e7d9e0000c0800000653020001364cc09f47b26c9d97d9e39b2764067b26c9d9051ec9b2765f67b26c9d9
noncomputable def c1839trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3ec01cd8f8cfb007363ea3ec01cd8f8067cd93b3200005d468680678073b327d9e01cecc9f67cd93b32
noncomputable def c1839trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158086849550) c1839trll c1839trlr
noncomputable def c1839trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19e5d4696a8fb4d9363eb3ed364d8facfa4d9363e0029364d8f8cfa4d9363ea3e9364d8f8cfb4d9363e
noncomputable def c1839trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d94000328df478005b6a0194000328df650005d667d1e5d46969f679751a5a019400175981478005b6a
noncomputable def c1839trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87937063514) c1839trrl c1839trrr
noncomputable def c1839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886650430) c1839trl c1839trr
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2149512038873) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x175364c039b26c1cd800140018000), (unpackWindows 15 3 5 0x167da8fb19f6b3e947d0cfa00147d9efa3c14780cf7d9403280030000), c1839t⟩
theorem c1839tlll_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tlll.values = true := by
  decide +kernel
theorem c1839tllr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tllr.values = true := by
  decide +kernel
theorem c1839tll_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3091034290124) c1839tlll c1839tllr (by decide +kernel) c1839tlll_closed c1839tllr_closed
theorem c1839tlrl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tlrl.values = true := by
  decide +kernel
theorem c1839tlrr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tlrr.values = true := by
  decide +kernel
theorem c1839tlr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2816156403005) c1839tlrl c1839tlrr (by decide +kernel) c1839tlrl_closed c1839tlrr_closed
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1839tll c1839tlr (by decide +kernel) c1839tll_closed c1839tlr_closed
theorem c1839trll_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trll.values = true := by
  decide +kernel
theorem c1839trlr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trlr.values = true := by
  decide +kernel
theorem c1839trl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158086849550) c1839trll c1839trlr (by decide +kernel) c1839trll_closed c1839trlr_closed
theorem c1839trrl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trrl.values = true := by
  decide +kernel
theorem c1839trrr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trrr.values = true := by
  decide +kernel
theorem c1839trr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87937063514) c1839trrl c1839trrr (by decide +kernel) c1839trrl_closed c1839trrr_closed
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886650430) c1839trl c1839trr (by decide +kernel) c1839trl_closed c1839trr_closed
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2149512038873) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 918599477
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33303803330cc00d00c00fc03c43c2
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 1046599477
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc03303cccce0f08c0e3f3800d03c43f103f003003c03f00ff030d
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 1238599477
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfce3038cce00cc00d0c343fc00c00fc03c43c2
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 86639477
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403003f000d
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 150639477
noncomputable def c1844tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1844tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f1c3c4cf10cc7331cff0031c0c4f31
noncomputable def c1844tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1844tll c1844tlr
noncomputable def c1844trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0b0c233083c23008f02c03430dcc340c2
noncomputable def c1844trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cfce000f00333383ce3c380cec33b3ce
noncomputable def c1844tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1844trl c1844trr
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1844t⟩
theorem c1844tll_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tll.values = true := by
  decide +kernel
theorem c1844tlr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tlr.values = true := by
  decide +kernel
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1844tll c1844tlr (by decide +kernel) c1844tll_closed c1844tlr_closed
theorem c1844trl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844trl.values = true := by
  decide +kernel
theorem c1844trr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844trr.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1844trl c1844trr (by decide +kernel) c1844trl_closed c1844trr_closed
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 214639477
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c2303800d00c00fc03c4002
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 278639477
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403003f000d
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 406639477
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403003f000d
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 470639477
noncomputable def c1848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc4f3103c70f130c4331cff0031c0c7331
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1848tll c1848tlr
noncomputable def c1848trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0b0c233083c23008f02c03430dcc340c2
noncomputable def c1848trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cfce000f00333383ce3c380cec33b3ce
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1848t⟩
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tll.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tlr.values = true := by
  decide +kernel
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848trl.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848trr.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 534639477
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c2303800d00c00fc03c4002
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 598639477
noncomputable def c1850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403003f000d
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1850t⟩
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  decide +kernel
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 726639477
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03f03fc03c4cf000c0c303cc0ff0
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333338fce00ccc0e03343cd0f08f0e
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 790639477
noncomputable def c1852tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1852tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc7f3103c70f10cc7331cff0c31f0c4f31
noncomputable def c1852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1852tll c1852tlr
noncomputable def c1852trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0b0c233083c23008f02c03430dcc340c2
noncomputable def c1852trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccfce00cf03333383ce3c380cec33b3ce
noncomputable def c1852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1852trl c1852trr
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1852t⟩
theorem c1852tll_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tll.values = true := by
  decide +kernel
theorem c1852tlr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tlr.values = true := by
  decide +kernel
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1852tll c1852tlr (by decide +kernel) c1852tll_closed c1852tlr_closed
theorem c1852trl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trl.values = true := by
  decide +kernel
theorem c1852trr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trr.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1852trl c1852trr (by decide +kernel) c1852trl_closed c1852trr_closed
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 854639477
noncomputable def c1853tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c0ccf033cc3cf30303c3cc3030cc3c030000c0c030330c3c330
noncomputable def c1853tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c0fc30cf00f3c33cf0c03c330f0cff030fc3c3f0f3fc0033c
noncomputable def c1853tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c1853tlll c1853tllr
noncomputable def c1853tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c730f10fcc73f31003c43331cccc4cffc333f0c3fc00cc40f31
noncomputable def c1853tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300340c0dcffc4fff10003733f13cfc4fcf10f3c73cf10cfc43ff1
noncomputable def c1853tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1853tlrl c1853tlrr
noncomputable def c1853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1853tll c1853tlr
noncomputable def c1853trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc08f302cf008fc020cc0b30023c008cf0d30c340f0d0c0083c02
noncomputable def c1853trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0b3fc200f0833c2ccf080cc20f30830c2cfc08ff02cc30b3cc2
noncomputable def c1853trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c1853trll c1853trlr
noncomputable def c1853trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33803cecc3380cce3333b330e0fc3b3c0ecc0383c0e0cc3b3f0e
noncomputable def c1853trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cf3c330c0cf3033030cc3fcecff380fce0cf3b33ce33f380033
noncomputable def c1853trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1853trrl c1853trrr
noncomputable def c1853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1853trl c1853trr
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c1853t⟩
theorem c1853tlll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlll.values = true := by
  decide +kernel
theorem c1853tllr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tllr.values = true := by
  decide +kernel
theorem c1853tll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c1853tlll c1853tllr (by decide +kernel) c1853tlll_closed c1853tllr_closed
theorem c1853tlrl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlrl.values = true := by
  decide +kernel
theorem c1853tlrr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlrr.values = true := by
  decide +kernel
theorem c1853tlr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1853tlrl c1853tlrr (by decide +kernel) c1853tlrl_closed c1853tlrr_closed
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1853tll c1853tlr (by decide +kernel) c1853tll_closed c1853tlr_closed
theorem c1853trll_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trll.values = true := by
  decide +kernel
theorem c1853trlr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trlr.values = true := by
  decide +kernel
theorem c1853trl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c1853trll c1853trlr (by decide +kernel) c1853trll_closed c1853trlr_closed
theorem c1853trrl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trrl.values = true := by
  decide +kernel
theorem c1853trrr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trrr.values = true := by
  decide +kernel
theorem c1853trr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1853trrl c1853trrr (by decide +kernel) c1853trrl_closed c1853trrr_closed
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1853trl c1853trr (by decide +kernel) c1853trl_closed c1853trr_closed
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 918639477
noncomputable def c1854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33303803330cc00d00c00fc03c43c2
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  decide +kernel
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 1046639477
noncomputable def c1855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380333c383c23038cce00340f10fc40fc00c00f00ff030d
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1855t⟩
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  decide +kernel
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 1110639477
noncomputable def c1856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x330f08c0e03c403003f000d
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1856t⟩
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  decide +kernel
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 1174639477
noncomputable def c1857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f303c0cf333cc3c33f000c3030ccc003c
noncomputable def c1857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c4ff1ccc4f310ff33fc0cc40f1
noncomputable def c1857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1857tll c1857tlr
noncomputable def c1857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c23c080c20c3730d300b0c2
noncomputable def c1857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccfce00cf03333383ce3c380cec33b3ce
noncomputable def c1857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1857trl c1857trr
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1857t⟩
theorem c1857tll_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tll.values = true := by
  decide +kernel
theorem c1857tlr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tlr.values = true := by
  decide +kernel
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1857tll c1857tlr (by decide +kernel) c1857tll_closed c1857tlr_closed
theorem c1857trl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trl.values = true := by
  decide +kernel
theorem c1857trr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857trr.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1857trl c1857trr (by decide +kernel) c1857trl_closed c1857trr_closed
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 1238639477
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33f38f0e33380330f0800d0c343fc00c00fc03c4c0e
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
