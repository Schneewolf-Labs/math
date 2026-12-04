import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c1673M : Machine 4 := unpackMachine4 21349287597
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 21413287597
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 21541287597
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff83f233f83f303c43fcfff3c3c00c03f0f3f03f1
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 21605287597
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe0fc8cfe0fcfffc03c7cfc00c3c3c0ff03f1
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 21669287597
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 21733287597
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff33f8ffe0fcfffc03c7cfc00c3c3c0ff03f2
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 21797335597
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfe0f343f23ffbcfcfff3c3c00c0330fcf00f1
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 21797415597
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfe0ff43f23ffbffc03c7c3c00c03f0f3f03f1
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 23077287597
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff3ff8cfe0ff8cff03c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 24421287597
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0ccfe3ff8cff03c43fcfff00fc00c3c3cf3f03f2
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 24549287597
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff3ffc03c4cfc00c0c3cf0f3cfc
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c333f83fe3ff80ff
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 24613287597
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff3ff83c333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 24741287597
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0ccfe3ff8cff03c7cfcfff3c3c00c0330fcf03f2
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 24869287597
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc830fe03cc803f20cfcbf3fcffff3f03c000c0f03cfc3f000f1
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff3cff8fffe03f0c03ff
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 2) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 24933287597
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0c0cffe000c3c30fcbffc03c7f3c00c3c3cf3f0cfe
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 25061287597
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcccfe3ff8cff03c4ffcfff0cfc00c3c3cf3f03f2
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 25189287597
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 25253287597
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 25381287597
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcccfe3ff8cff0fc7ffc03c7c3c00c03f0f3f03f2
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 25445287597
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3f333f8ffe33fc0f10fc7cfc00c3c3cfff03f2
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 25509287597
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 25573287597
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ff83f333fc0f10fcbcfc00c3c3cfff0cfe
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 104495297
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cf1f034ccd03c70f100c3030c030cf1
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 168495297
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd03cbc0d33c7cf13337c3103c700c00c303000c70f1
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff80030ffb3fe3ff8c3e33f8ff20fcb3f2ffcbcfe
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 232495297
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c32f034ccdf3370f133c700c00c303003c7cf1
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe000c3fecff8ffeffc8cfe0fcb3f23fcbcfe
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 296495297
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cf1f034ccd03c70f100c3030c030cf1
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 424495297
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cf1f034ccd03c70f100c3030c030cf1
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 488495297
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2f3340f2f034cf1f3c4ccd03c7031f0c700c00c303000c70f1
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8003cffbcfe0ff8ffef0fbff230fb3f2f3c83f23fc8cfe
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 552495297
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f034ccdf3370f133c700c00c303003c7cf1
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff80030ffb3fe3ffbff233fb3f2f0c83f23fcbcfe
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 744495297
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd33c7cf1f03700c03c4c3000c303000330f1
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff80330ffb3fe3ffbff233fb3f2f3343f23fcbcfe
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 808495297
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3c4c0df0340f1c3c700c00c303030c4cf1
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff80330ffb3fe3ffb0fe33fbff2cfc8ff203fbcfe
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 872495297
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30cbcf1f034ccd03c70f100c3030c030cf1
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe00cc3fecff8ffeffc8cfe0fcb3f23fcbcfe
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 936495297
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0fcbcf1f034ccd03c70f100c3030c030cf1
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccffefff8033f3f83fe3fcbff233fb3fe
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 1128495297
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cf1f034ccd03c70f100c3030c030cf1
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 1192495297
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3340f2f3c7c0d33340f1c3c700c00c3030f0c4cf1
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff80330ffb3fe3ff8c3e33f8ff20fcb3f2ffcbcfe
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 296495397
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2f034ccdf3370f133c700c00c303003c7cf1
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00fffe000f0030ffb3feffc8cfef3f8ffe
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 936495397
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cc3fe0fc8cfe3ff8ccdf3c7c0d03c4030c0c300c33c7ccd
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 104495497
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cf1f034ccd03c70f100c3030c0f0cf1
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 168495497
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd33cbc0d33c7cf13337c3103c703c00c3030c0c70f1
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8c030ffb3fe3ffbc3e33f8ff20fcb3f2ffcbcfe
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 232495497
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32f034ccdf3370f133c703c00c303003c7cf1
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe300c3fecff8ffeffc8cfe0fcb3f23fcbcfe
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 296495497
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0fcbcf1f034ccd03c70f100c3030c0f0cf1
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300cffefff8003f3f83fe3fcbff233fb3fe
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 424495497
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c7c0dc0f00f100c303000f30f1
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300f3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 488495497
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3337cf1003700d03c70f100c3030c0f0cf1
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe300c3fecff8ffeffc8cfe0fcb3f23fcbcfe
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 552495497
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0fcbc0df3c4c0d33340f1c3c703c00c303030c4cf1
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe300f3fef3f83fe3ff80fec3f803e3fcbff2c0f8cfe
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 744495497
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c7c0dc0f00f100c3030f0c30f1
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 808495497
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf334cf1f3c7c0df0c40f100c3030c0f30f1
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 872495497
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0cbcf1f034ccd03c70f100c3030c0f0cf1
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 936495497
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0fcbcf1f034ccd03c70f100c3030c0f0cf1
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c33f3f83fe3fcbff233fb3fe
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 1128495497
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccdf3c7c0d03340f1c3c403c00c3030c0f0cf1
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe30cc3fecff8ffeffc8cfe0fcb3f23fcbcfe
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 1192495497
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f23037c0d33370f133c703c00c303003c7cf1
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe30cc3fecff8ffec3f8cfe3fcbff203fbcfe
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 104519217
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00cff2ffc8cfef0343f200c00f1c3c73f2
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 168519217
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00ccfef3fbff2cfc8ff230fb0f2f0340f203c403000c7c31c3c43f2
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 232519217
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fb003ffcb3f23fc8cfef0c803230cb0f100c00f1f0343f2
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 296519217
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003ffc8cfef3f83f2cfcb0f100c00f1f034ff2
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 1704519217
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0340cdc3340f100c0c30f0c30f1
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3fb003003fff20fcb3f23fc8cfe
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 14504519217
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0340cdc3340f100c0c30f0c30f1
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff3fb00300ffff20fcb3f23fc8cfe
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 488519217
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00c3f203f8cfe03c4c0d00c0c31f0c7c0d
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 552519217
noncomputable def c1730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3f233f8c3200c00f1f037c32
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  decide +kernel
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 1896519217
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f23337ccdcfc8cf1f3c40f100c3030c3c7c0d
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff00c00fc03fffec00f3fef3f83fe3ff8c03
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 14696519217
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0fc80cdc334ccd03c70f100c0c30f0c3c0d
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03ff3fb0033fcbff233f8c03
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 2024519217
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fb033ffcb3f23fc8cfec337c0d03340f100c0c30c3c43f2
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 3304519217
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc0d03370cdf0c40f100c0c3000c70f1
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33fbcfec0cfff20fcb3f23fc8c3e
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 4584519217
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203370cd00cb0f100c0c3003c7c0d
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfec0cfff20fcb3f23fc8cfe
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 5864519217
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cccfe3fcbff2f3f83f203370cdc3c403030c00f1f0373f2
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 8424519217
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cdf3c7c0dc3340f1c3c4c3000c3030f0c0cf1
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f3ffbffec0cfcfe0ffbff2cfc8ff233fb3fe
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 9704519217
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2f0340cdc337c3103c403100c0c30c0c70f1
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033003fc3e33fbcfe3fcbff2f3c83f2cfc8c3e
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 10984519217
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00cb0f100c0c3003c7c0d
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33fbcfec0ccff2f0c83f2cfcbff2
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 12264519217
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c033c0cccfe3fcbff2f3f83f203370cdc3c403030c00f1f0373f2
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 14824519217
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fb033ffcb3f23fc8cfec337c0d03340f100c0c30c3c43f2
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 16104519217
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3037c0d03340f100c0c3030c70f1
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fbcfec0cc0fecfc8ff2ffcb0fe
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 17384519217
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cdc3370f100c0c3003c7c0d
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfec0cfff20fcb3f23fc8cfe
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 18664519217
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd03c70f100c0c30f0c3c0d
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0ccc3300fccfecfc8ff2ffcbcfe
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 21224519217
noncomputable def c1745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd3fc7ff1c3c43f1cfc7c0d
noncomputable def c1745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1745tll c1745tlr
noncomputable def c1745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffbff233fbcfe0fcb3f2cf34fcdff34ff2
noncomputable def c1745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3ffbffec0cf03f
noncomputable def c1745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1745trl c1745trr
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1745t⟩
theorem c1745tll_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tll.values = true := by
  decide +kernel
theorem c1745tlr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tlr.values = true := by
  decide +kernel
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1745tll c1745tlr (by decide +kernel) c1745tll_closed c1745tlr_closed
theorem c1745trl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trl.values = true := by
  decide +kernel
theorem c1745trr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745trr.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1745trl c1745trr (by decide +kernel) c1745trl_closed c1745trr_closed
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 22504519217
noncomputable def c1746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fb033ffcb3f23fc8cfec337c0d03340f100c0c30c3c43f2
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1746t⟩
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  decide +kernel
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 23784519217
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0340cdc3340f100c0c30f0c70f1
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fbcfec0cfff20fcb3f23fc8c3e
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 808519217
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfe03f8ff2ffcb0fe0fc8c0df0340f100c0c31c3c73f2
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 872519217
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfff2cfc8ff233f8c32f0cb0f100c00f1f0343f2
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 936519217
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cfcfeffc8cfec0cc3f2cfcb0f100c00f1f034ff2
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 2408519217
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8ccdf3343f233c7cf100c00f1c3c7c0d
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3ffbffec0cc3feffc8cfef3fb3fe
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 15208519217
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f203370cd3334cf1f3c40f100c0c30c3c7c0d
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcffefffb033f3f83fe3fcbff233fb3fe
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 1192519217
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0cc3f2f0f8cfef034cf200c3c3103c7cf2
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 104535297
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec00fff2cfc8ff233fb0f1f037c0c00c0c0c03c43f2
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 296535297
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00333f8ff2ffcbcfe0fcb0f1f037c0c00c0c0c03c73f2
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 744535297
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1033c4300cccfc33ff00f0303f30cc3c00330000c330300ccc33cf0
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccccf330c3f83cfe300ccc3cd33f34c0cd3cc34ff0d0333403f2
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 936535297
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc3333f8ff2ffcbcfe0fcb0f1f037c0c00c0c0c03c73f2
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 1320535397
noncomputable def c1758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc8cfe03c40303033c0d
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  decide +kernel
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 2600535397
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe003c0f20fc8c3ef0c40f100c0c0c00c7c0d
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 3880535397
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8032c0c8c3203c70f100c0c0cf033c0d
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303ccfecfc8ff2ffcbcfe
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 7720535397
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc8cfe03c40303033c0d
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 9000535397
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe003c0f20fc8c3ef0c40f100c0c0c00c7c0d
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 10280535397
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe0003cf032fc0c803f23c0340032000c0300c003c43032
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 14120535397
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f803ffc340cd0fc8c0c03c433000c0c303cc3c0d
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 16680535397
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0fc8cfe00ffc0d30cbc0c00c0c0c03c7c32
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 20520535397
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff803f0fcbccdff34cfef0340f10fc4c0c00c00f03c33f0d
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 21800535397
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0fc8cfe03c40303033c0d
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 23080535397
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f230f8cfe03c7c0d00c0c0cf0c40f2
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 104535497
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdf3c7c0dc3c7f3c03c4cf1ccf3c3c0cf303c00c303030f0f3c
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3300cffefffbc030ff8cfef3f8ff20fcb3f2ffcb3fe
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 296535497
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03000f00333f8ff2ffcbcfe0fcb0f1f037c3c00c0c3c03c73f2
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 744535497
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cc3f23337ccd33f80f13cf3f3cf0f0030f0c0c3c0cf3c0d
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 936535497
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f233f80f100c0c3cf0f3c0d
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 2600535597
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3f233f800d00c0c3c03c7c0d
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 7720535597
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffc343f233f80f100c033030f3c0d
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 9000535597
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dfcc40f1f3c7c3100c0c3c3cf0331
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccfe3ff8c3ef3340f20fc8f3e
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 14120535597
noncomputable def c1776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8cfe03c403030f3c0d
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  decide +kernel
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 16680535597
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0fc8c3e33f80f100c0c3cf0c7c0d
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 20520535597
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff80ff0fcbccdff34cfef0340f10fc4c3c00c03f03cf3f0d
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 21800535597
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe03fc3f2f337fcd33f83f1f034f3c00c0c3c03c7f0d
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 23080535597
noncomputable def c1780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0fc8cfe03c403030f3c0d
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  decide +kernel
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 5224559217
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcfeffc8cfec00c3f2cfcb0f100c00f1f034ff2
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 5544559217
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cc0f33fb0030c0ff0d03340f100c0c30f0343f2
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 6184559217
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37c0dfc37ccd3fc00f100c00f033c03f1
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f0f3cfccc0fc0cc3330fc8cfe3ffb333
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 7720559237
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fc8cfe03c40300033c0d
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 7720559257
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe303c0f20fc8c3ef0c40f100c000c00c7c0d
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 7720559277
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f1f0340323033c0c00c000cc0300f1
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe303cff2f0c83f2cfcbff2
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 7720559337
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fc8cfe03c40300033c0d
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 7720559357
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe303c0f20fc8c3ef0c40f100c000c00c7c0d
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 7720559377
noncomputable def c1789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c80f13037c0df030c3100c000c3033c31
noncomputable def c1789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfe003cc0ff0f80fe0fc803e30f8cfe
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1789t⟩
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  decide +kernel
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 7720559457
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c3f203f8cfe03c4c0d00c003c30c7c0d
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 7720559477
noncomputable def c1791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0c83f233f80f1f034c3c00c003cf0f0c32
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1791t⟩
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  decide +kernel
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 7720559537
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f33fbfcd0fc8ffefc343f1f03403c00c00f003c7ccd
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 7720559557
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f0fc8cfe03c403000f3c0d
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 7720559577
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3f230f8cfe03c7c0d00c003cf0c40f2
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 9384559217
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccfe000fc0d00c00f100343f2
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 10024559217
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f00ccc0f33fbfcd0fc8ffefc3400df0340f100c00f00fc7ccd
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 11944559217
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c3f200c00f1f034cfe
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 12584559217
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0f3ff83f233f8033f337c0dfc340f100c00f00fc7fcd
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 14504559217
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d3337ff003c7c0d33c3cf000c3c30fcc0ff0
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc30330fc33f0fc8cfe0f34fcdff34ffe
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 15144559217
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037f0dffc00f10fc4cf0f3c3f3000c3c3003c0ff0
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcffe0cccc3fff343f2f3343cd3f34cfe
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 15336559217
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd03c7c0dfc37cf03fc3f3000c3c3033c3ff0
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0f30fccc3f33f8ffe3f37fcd0fc8333
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 20520559237
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f233f80f100c000c0333c0d
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 20520559277
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc34ccdf034ff13034f0d33c4f3103c40cc00c00f030c43f1
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfc03f0ff8ffe30fc33e03f83f23f37fcd00f8cfe
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 20520559297
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfcffe0fc8cfe00ffccdf037f0d03c403003c00cc0fc7fcd
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 20520559337
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc343f233f80f100c03300333c0d
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 20520559357
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d03c7cf1f03433100c00ccf0c7f31
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcffe30fcf3e03c83f230f8cfe
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 20520559377
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1f0c7f3103c4ccc00c00f00333ccc
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337c0d0fc4ff1ffc7f0d
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0cf8f3efcf8ff20cc8cf20fcbc3e
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ff8ffefffbc3f
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 20520559437
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4c3c3cf00fc03c3cf000c3c30fcc3ff0
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfccfe3ff8c3f3f37fcdfc34ccdf3343f2
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 20520559457
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df0340f100c00f003f03f1
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fccfef337fcd0fc8ffe
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 20520559477
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0fc8c3e33f80f100c00fcf0c7c0d
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 20520559497
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fc8cfe03c403003f3c0d
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 20520559537
noncomputable def c1812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f33fbfcd0fc8ffefc343f1f0340fc00c03f003c7ccd
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1812t⟩
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  decide +kernel
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 20520559557
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccfeff343f23ffbc0dfc340f100c00fc0fc7ccd
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 20520559577
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fc8cfe03c403003f3c0d
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 22184559217
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0fc8cfe0c0ff0d00c00f1f0340cd
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 22824559217
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3f33fbfcd0fc8ffe0337c0dfc340f100c00f00fc7ccd
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 24744559217
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0f0ccfe3ff8c3fff37f0df3340f100c0330f0343f2
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 25384559217
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3ff83f233f83f3f337c0dfc340f100c03f00fc7fcd
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 104575297
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfe3fc83f2cfcbff233f70f1f0f7c0c00c3c3003c7cfd
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 168575297
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f1f0f4cfd00c7c3100c3c30f0300f1
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330f8cfef3f8ff2c3c83f2cfcbff2
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 232575297
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0f4cfdf3f40f100c3c30f0330f1
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3f8ff2f0c83f2cfcbff2
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 296575297
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcfe000fff2cfc8ff233fbcfdf0f4cfd03c4030f0c3c0cc3c43f2
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 424575297
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfec00fcfd03f4cfd0fcbc0c03c7c3000c0c303033c3d
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 488575297
noncomputable def c1824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfe0fc8cfdf3f40fe30f7c3103c7c0c00c3c3030c7c3d
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1824t⟩
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  decide +kernel
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 552575297
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fb00330cbc320fcbc3d33f7c0c00c3c3003c7cfd
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 744575297
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1f0f4c0c00c0c30f0c3c0c
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ffc8cfef3fb3f233f7cfd0fc8ff2
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 808575297
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4c3df0f4c3100c3c30f0300f1
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 872575297
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c30f0330f1
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3f8ff2f0c83f2cfcbff2
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 936575297
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c30f0330f1
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cccfecfc8ff2ffcbcfe
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 1128575297
noncomputable def c1830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333ffbffe33fbcfd0fc83fef0f4cf1f3c7c0c00c3c3003c4cfd
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1830t⟩
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  decide +kernel
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 1192575297
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303333fbcfe0fc8cf2f3cbc3e33f40f1f0f7c0c00c3c30f0c7cfd
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 7720575397
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf0fd00fc830fefc03000f1000c3f0300c030f03d
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 20520575397
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf10f333fccc0c333fc0cfcc33f0ccff3c3f0f0033c3fc30000c3f030fccc3f00c
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33f3f0fc033f0cff830fe0f3f8f03f00fc8fcfd3cff4f33d3c0f4fc3d3c3f40ff2
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 104575497
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cffefff8cfef3f43f20ffbc3d33c7cf1f0f0030c0c3c3003c4cfd
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 168575497
noncomputable def c1835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfef3f83f233cbcf2f0f8cfd03c7c3dc0c4030f0c3c3cf0c7cfd
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  decide +kernel
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 232575497
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0f4cfdf3f40f100c3c30f0f30f1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ccfef3f8ff2f0c83f2cfcbff2
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 296575497
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f40f100c3c30f0f30f1
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00ccfecfc8ff2ffcbcfe
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 424575497
noncomputable def c1838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef00ccfdf3f43f2f0f00f100c3c3030f3c3d
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1838t⟩
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  decide +kernel
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 488575497
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef00ccfdf3f43f203c4c3d00c3c30f0f3c3d
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 552575497
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc03f0f83f230f8cfe33f40f1f0f7c3c00c3c30f0c7cfd
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 744575497
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd0fc8cfe03c7c3d00c3c30f0f0cfd
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 808575497
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc33f3f43f233f80f1f0f7c3c00c3c30f0c4cfd
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 872575497
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef0cfcfdf0c83f203c7c3d00c3c30f0f0cfd
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 936575497
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd0fc8cfe03c7c3d00c3c30f0f0cfd
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 1128575497
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd0fc8cfe03c7c3d00c3c30f0f0cfd
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 1192575497
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cfcfd0fc8cfe03c7c3d00c3c30f0f0cfd
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 7720575597
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcff3fffcfc3f0333c0fcf3fcfcfffc3fcf0fcfc00330000c3f030fc3c3f03c
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c30fe0f3f80ccf3fff4f0fd3cff4f33d033c4f03d3fcf403f2
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 20520575597
noncomputable def c1848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4f03d0fff3fffc003c7f0fc0cff00ff0000c3f030fc0f3f3fc
noncomputable def c1848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffc3ffe3c3fcf3ff03fc830fe3cff4fffd00fc833fe
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1848t⟩
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  decide +kernel
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 1384599217
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffffbc030ff83f233f8ffe33f7cf1f0f40f100c303033c7cfd
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 2664599217
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7cf1f0f4cfdf0c40f100c3030c0c4cf1
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cffefffbc0333fbcfef3c83f2f0f83fe
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 3944599217
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3233f7cfdc0c8cf1f3c40f100c3030c3c7c3d
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03f3fe3ffbffe33fbcfecfc8ff2ffc83fe
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 5224599217
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbc3d33f7cfdc3c4cf100c303003c7cf1
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fffec00fc030ffb3feffc8cfef3f8ffe
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 9064599217
noncomputable def c1853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fffef00c3fe0fc8cfe3ff8cfd30f7c3d33c4030c0c00f1f3c7cfd
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  decide +kernel
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 10344599217
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffef00fcfe30fbc3e33f83fe
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 11624599217
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f0f4cfdf3f4cf100c303003c7cf1
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0030ff8ffefffbc03
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 14184599217
noncomputable def c1856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffef00c3fe0fc8cfe3ff8cfdf3c7c3d03c4030c0c3c3033c7cfd
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1856t⟩
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  decide +kernel
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 15464599217
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7cf1f0f40f100c3030f0c4cf1
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fe0fc8cfef3f8ffe
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 16744599217
noncomputable def c1858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffef00c3fe0fc8cfe3ffbcfdf0f4cfd33c4030c0c00f1f3c7c32
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  decide +kernel
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 18024599217
noncomputable def c1859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffffbc030ff83f233f8ffe33f7cf1f0f40f100c303033c7cfd
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  decide +kernel
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 21864599217
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ffffbc030ff83f233f8ffe33f7cf1f0f40f100c303033c7cfd
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 23144599217
noncomputable def c1861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffef00c3fe33fbcfe3ffbcfdf0f4cfd33c4030c0c00f1f3c43f2
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1861t⟩
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  decide +kernel
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 168599217
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc030fcbc3e33fbc3d33cbc3100c303103c7cf2
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 232599217
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc03ffcb3f23fc8cfef0cb03230cb0f100c00f1f0f43f2
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 296599217
noncomputable def c1864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00fcfeffc8cfe000c3f2cfcb0f100c00f1f0f4ff2
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1864t⟩
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  decide +kernel
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 424599257
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc03f0fbcf20fc8cfef0f7c3103c7c0c00c0c0cc0c4cf2
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 424599277
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfef3f8ff20fcb3f2ffc8c32f0f703203c40303033c0cc3c7c32
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 424599337
noncomputable def c1867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0f43f233fbc0c00c000c30300f1
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1867t⟩
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  decide +kernel
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 424599357
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c3103c7c0c00c000c3030031
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcfe300cc3ef0f40f20fc8cfe
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 424599377
noncomputable def c1869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfef3fbc3e00f8c3e03fbc3d03c4c3d30c40303033c0cf0c43f2
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1869t⟩
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 1) c1869t.values = true := by
  decide +kernel
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 424599457
noncomputable def c1870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c3f233fbcfef0c40f100c0c3cf0f3c3d
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1870t⟩
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  decide +kernel
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 424599477
noncomputable def c1871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0c83f233f80f100c0c3cf0f3c3d
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1871t⟩
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  decide +kernel
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 424599497
noncomputable def c1872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3f233f80f100c0c3cf0f3c3d
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1872t⟩
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 1) c1872t.values = true := by
  decide +kernel
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 424599577
noncomputable def c1873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00c3f203f8cfe03c4c3d00c0c3cf0f3c3d
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1873t⟩
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 1) c1873t.values = true := by
  decide +kernel
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 488599217
noncomputable def c1874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030fc8cfe30f403003c7c3d
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1874t⟩
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  decide +kernel
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 552599217
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3e33fbcfef0f43f200c3c3103c4c3e
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 1) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 1896599217
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03303cffe33f83fefffbcfdf0f4cfd33c4030c0c00f1f3c43f2
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 14696599217
noncomputable def c1877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3f233fbc03f0f4cfd00c3c3003c7cfd
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1877t⟩
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 1) c1877t.values = true := by
  decide +kernel
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 2024599217
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fffef0cc3fe0fc8cfe3ff8cfdf3c7c3d03c4030c0c3c3033c7cfd
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 3304599217
noncomputable def c1879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcfef0cfc3ef3c83f233fbcfdf0f4cfdf0c4030f0c303103c4cf2
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1879t⟩
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  decide +kernel
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 4584599217
noncomputable def c1880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfdc0cb0f100c3c3003c7c3d
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfef0cfff20fcb3f23fc8cfe
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1880t⟩
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tl.values = true := by
  decide +kernel
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 1) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 5864599217
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd03c70f100c0c30f0c3c3d
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cfc33303ccfecfc8ff2ffcbcfe
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 1) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 9704599217
noncomputable def c1882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fcfd0fc8cfe30f7c3d00c3c3003c4cfd
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  decide +kernel
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 10984599217
noncomputable def c1883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f33f8c3ef0fbcfef3f7c3d33f7c3100c3c3003c43f2
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1883t⟩
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 1) c1883t.values = true := by
  decide +kernel
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 12264599217
noncomputable def c1884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cc3f233fbc3333f7c3d03f7c3000c0c3003c7cfd
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1884t⟩
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 1) c1884t.values = true := by
  decide +kernel
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 14824599217
noncomputable def c1885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbc33f0f4cfd00c3c3003c7cfd
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1885t⟩
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  decide +kernel
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 16104599217
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f0fc8cfef3fbc3d33f7c3100c3c3003c7cfd
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 17384599217
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffc320fc8cfef0f4cfd00c3c3003c7cfd
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 18664599217
noncomputable def c1888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbc33f0f4cfd00c3c3003c7cfd
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1888t⟩
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  decide +kernel
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 22504599217
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbc33f0f4cfd00c3c3003c7cfd
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 23784599217
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc3f233fbcfef0f4cfd00c3c3003c7cfd
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 808599217
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3d00c3c3103c43f2
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 872599217
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330fc8cfef0f403003c7c32
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 936599217
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33fbc33f0f403003c43f2
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 1064599237
noncomputable def c1894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33ffcb3f23fc8cfef0f40f1c3c4ccc00c300cf3303f2
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  decide +kernel
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 1064599257
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4ccc00c00ccc333ccc
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfe30cfff20fcb3f23fc8cfe
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 1064599277
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4c3df0f4c3100c0cccf3300f1
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f80fe3fcbff2c0fb0fe
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 1064599337
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f4f33d3ff3000f13c0f4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc3300fc830fe0f3fbf333
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 1064599457
noncomputable def c1898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f233f80f100c0cfcf3f3c3d
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1898t⟩
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  decide +kernel
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 1064599477
noncomputable def c1899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cc3f2f0f8cfef0c40f100c0cfcf3f3c3d
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1899t⟩
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  decide +kernel
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 2408599217
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffffbc330ff83f233f8ffe33f7cf1f0f40f100c303033c7cfd
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 15208599217
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbc33f0f4cfd00c3c3003c7cfd
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 1192599217
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3333fbcfef0f403003c43f2
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 1320615297
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec03fff2cfc8ff233fb0f1f0f7ccc00c0ccc03c43f2
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
