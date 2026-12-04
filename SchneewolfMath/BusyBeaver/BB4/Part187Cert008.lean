import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part187
noncomputable def c1693M : Machine 4 := unpackMachine4 24493415217
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3fe0f0c0ff0f080fd0ff40f100c03f00fc40fe
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 24749287217
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff30fcf3f33fc0fe0ff80f100c03300f083c3
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 25069287237
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2c3c43c2cf0bccc00c300c33300f1
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffccc3f03ff3f303fb0fe0fccff3
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 25069287337
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f330fcf3f03c43c200c030c33300fe
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 25069287397
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff30fc3f300fc33f03f80f10f08f0c00c0c0c33300f3
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 25069287497
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f303f83fe03c403033f0ffc0f08c3f
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 25069287537
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f0ff83f303fc3c203c43f10ff00300fc0cfc3ff00fe
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 25069287577
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc3c203f8ffc00c0cfc03c43fe
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 25069287597
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc3c203f8ffc00c0cfc03c43fe
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 25389287217
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc3c203f80f100c03f00fc43fe
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 25453287217
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fc0fe0ff83f100c00f10f083f3
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 125319257
noncomputable def c1704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe000c00d00c00cc03c43c2
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1704t⟩
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  decide +kernel
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 125383257
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c203f80f100c00cc30c403d
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 125391257
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00803d00080f100c00ccc3330f1
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe0f0b3c23f0b0fe
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 2685287297
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3003c00300f80fe030c0f103080cc00c000c00c43c2
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 15485287297
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe0f0c0f100c00cc30c43c2
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 125335437
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c30f08fcdff340fef3340f13334ffcf3f03fcfff03cd
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 125343437
noncomputable def c1710tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1710tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c1710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1710tll c1710tlr
noncomputable def c1710trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f0d0334ccdf03430d03c400d3034f0d
noncomputable def c1710trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0fe0ff80c30f0803e3f37fcd030833e
noncomputable def c1710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1710trl c1710trr
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1710t⟩
theorem c1710tll_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tll.values = true := by
  decide +kernel
theorem c1710tlr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tlr.values = true := by
  decide +kernel
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1710tll c1710tlr (by decide +kernel) c1710tll_closed c1710tlr_closed
theorem c1710trl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710trl.values = true := by
  decide +kernel
theorem c1710trr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710trr.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1710trl c1710trr (by decide +kernel) c1710trl_closed c1710trr_closed
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 125351437
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3003f80cc300f0803cd03c08033e003c4033c003f030f0000c0f0300c0f030cd
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 125415437
noncomputable def c1712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3c203f8cfdfff00f1f3f43fc33f3cfcf0f0030f0c0c3c03f0ffc
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1712t⟩
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  decide +kernel
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 125423437
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3c203f83fe0ff4ffd0fc4cfdf3f7ffd
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 125295457
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c4c0d30c40f1c3c70fc0ff303c00c303003f33fc
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3fecff83c33f080fe3f343c2cf0b0fe
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 125303457
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33080f1c3c4c0dc3f303100c303c03f0c31
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0fecf08fc2c0fb0fe
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 125311457
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0fecf08fc2c3fb002303400203c403003f30fcc3c43c2
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 125319457
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3c3f8fc203fb0030f0b0f130370fc00c00fc03c73c2
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 125391457
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f4002c0080f100c00fcc3f30f1
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fecf08fc2ff0b0fe
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 7805287477
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3e03f83c303c43c200c033003f0c3e
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 9085287477
noncomputable def c1720tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70fc0cc73310cf333c00c003cc0f00fc
noncomputable def c1720tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2cc08f020308c02c3c4002c008302
noncomputable def c1720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1720tll c1720tlr
noncomputable def c1720trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30f833eccf803e0f0b3c23f0b03e
noncomputable def c1720trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcf0cfc3033ccc3c3f80c3c30c3c3
noncomputable def c1720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1720trl c1720trr
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1720t⟩
theorem c1720tll_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tll.values = true := by
  decide +kernel
theorem c1720tlr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tlr.values = true := by
  decide +kernel
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1720tll c1720tlr (by decide +kernel) c1720tll_closed c1720tlr_closed
theorem c1720trl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720trl.values = true := by
  decide +kernel
theorem c1720trr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720trr.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1720trl c1720trr (by decide +kernel) c1720trl_closed c1720trr_closed
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 20605287477
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0ff80fe33f8ffe0f080f10fc40fc00c03f00ff0c3e
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 21885287477
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8cfe0ff83c330f83f10f083fc00c00fc03c40fe
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 7805287497
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c43c203c43fccff30f103f033cccf003c00c3030c0f30fc
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cfc30f0f3c3303f3fe300f0fe3f080fe0ff8cc3
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 20605287497
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c303c403003f03c2
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 189295297
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0c0fe0f0803e000c00d033403100c000c03c40c2
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 189295457
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c203f80f100c003c30c40cd
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 189295477
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00b0cd000b0f100c003c03c40cd
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe0f0b3c23f0b0fe
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 189295497
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080cdc334cc203c70f100c003cc0c700d
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0f0fe3f0b03e03f8c03
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 1469319217
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03f83c3033403003c43c2
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 14269319217
noncomputable def c1730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0fe0f0c0cd00c0c3003c43c2
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1730t⟩
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  decide +kernel
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 189375237
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf13f303cccf300f1c330c0c033000c00c3030c030ccc
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f3fec3f83fe0f0f3c23f0b3fdc3f43fd0f080fe
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 189375297
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30803d03f70fd00c40f100c0c3030330f1
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c0c3c30c3c303fb0fecf08fc200fb003
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 189375477
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3f4002c00b0f100c0c3c03c40fd
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fecf08fc2ff0b0fe
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 189375497
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3083c203f70fd33080f1c3c4c3c00c0c30c0c703d
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3f30c3c3cf0f0fef00f03e3f0bfc203f8cc3
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 7869383217
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3d3cfc4fff10c0f400f1000c00f303c0c40cf1
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0fff803c300f3c30fe033f403c2003f80cfe
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 7869391217
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3e03f83c303f43c200c033003c4c3e
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 20669391217
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0ff80fe33f8ffe0f080fd0ff40f100c03f00fc4c3e
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 14269399217
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3c203f83c303f4cfd00c3c3003c7cfd
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 1597287257
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf03f80c30f0c0c20f0803100c000c03c403e
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 1597287457
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0fe0f0c0f100c003c30c43c2
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 2877295217
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf03f83c3003403003c43c2
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 14397287237
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c4cf13f303cccf300f1c330c0c033000c00c3030c030ccc
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffcf0cfc3c3fc3fecff80fecf08fc2c3f83c3
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 14397287277
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcfc303fc3c303fb0fecf0f3c2c0083c2c3c403030300f10008fc2
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 14397287297
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcfc303fc3c3000f003cf0c0fecf08fc2c3c403030300f10f0b0fe
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 14397287337
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f100c000c30303c2
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 14397287477
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c00bc020f0b0f100c0c3c03c4002
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3ff080fec3fb3c3
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 14397287497
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfecf08fc2ff0b0f100c0c3c03c43c2
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3000f003f00f3c3
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 14397287537
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff03f83f10f083fe3ff0cfc0ff0c3c00c03f003f00f1
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 14397287577
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c303c403030f03c2
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 14397287597
noncomputable def c1750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c303c403030f03c2
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1750t⟩
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  decide +kernel
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 765287237
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0feff080fe0fcf3c2c3c43c2f330030c030ccc03c4fc2
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 765295257
noncomputable def c1752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0feff080fe0fcf3c2c0343c203c40303333cccc3c4fc2
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1752t⟩
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  decide +kernel
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 765335257
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fcf30d03343c233300f100c0c300cc300d
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 765343257
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3c203f80f100c0ccc30c700d
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 765383257
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b0f1c0f4c3100c0cccf3300f1
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0fe3f0bfc203f83f3
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 765391257
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0f4002c0080f100c0cccf3330f1
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fecf08fc2ff0b0fe
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 765415257
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0fe0ffb3fdc3f43fd0f083f13f300f13fc003033c03f0333303d
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 765423257
noncomputable def c1758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcc3c2c3f73fd03f8cf13fc4fcc00c0ccc03c703d
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  decide +kernel
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 2045287297
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cff3ffcc3f303fb0fecfccfc20f0b3c203c40303333cccc3c7fc2
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 4605287297
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf080020f080f100c0cccf3330f1
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cff3ffcc3f3ff080fec3fb3f3
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 9725287297
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fe0fcc0f100c0ccc30c43c2
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 11005287297
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b002300bc0203c70f100c0cccf330002
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcfccff3ffcf0fe3f0bfc203f83f3
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 16125287297
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0b0f10f08c3100c0cccf3300f1
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcff3ffcc3f3ff080fec3fb3f3
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 17405287297
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2000b00230080f100c0cccf3330f1
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcfccff3ffcf0fe3f0bfc203f83f3
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 22525287297
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3f303f83fec0fccf13fc4fcc00c0ccc03c43c2
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 765335437
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f3ff343c203fbccd0f340f13ff3ffc3334fcd
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 765343437
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3403103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc3fe03cc33e0f0803e03fbfcdf334fcdfc37c0d0c34f0d33340c2
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 765415437
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f3f3f40f133f43c23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 765423437
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffbffdf3f43fd3ff43c2
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 765311457
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2f034002c0080f100c0cfcf3f30f1
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0fe3f0bfc203f83f3
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 765391457
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0f4002c0080f100c0cfcf3f30f1
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fecf08fc2ff0b0fe
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 765415457
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f080fe03c403033f3c3d
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 765423457
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303f83fefff43fd3ff43c233f43f1f0f4ffc00c0cfc03c7cfd
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 8445287477
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc2f008cc200080f1c3c700233f0f3cfcf033c00c3c3cccf3cfc
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfffccccfcfcfcf30fccff3c3fbc3e03fbfc2cf08fc2c0f8cf3
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 21245287477
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03c43f10f083fc00c03f033f0ffc
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffcffe33fbcfe0ffbffe
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 4605287497
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2000b0020f080f100c0cfcf3f30f1
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cff3ffcc3f3ff080fec3fb3f3
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 17405287497
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2000b002f0080f100c0cfcf3f30f1
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fcfccff3ffcf0fe3f0bfc203f83f3
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 21245287497
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f03f83f303c403033f03c2
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 23805287497
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffe0fcfcff33f83c203f8ffc00c0cfc03c43fe
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 25085287497
noncomputable def c1780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0ff83c203f8ffc00c0cfc03c43f3
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  decide +kernel
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 829295237
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0feff080fe0fcf3c2f3343c2c3c4030c0300f13334fc2
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 829295257
noncomputable def c1782tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f1c003400f1c03c430f130333c0cc000c0c030300330031
noncomputable def c1782tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f08c0c2f030803c2ccf34f3cd0c33730cd0cf37f3cd
noncomputable def c1782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1782tll c1782tlr
noncomputable def c1782trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f300fccc3fef0ff8c0f3c03f803fef0f0b003e003fb03fe
noncomputable def c1782trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff330fcfc3f303fcfcff3
noncomputable def c1782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c1782trl c1782trr
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1782t⟩
theorem c1782tll_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tll.values = true := by
  decide +kernel
theorem c1782tlr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tlr.values = true := by
  decide +kernel
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1782tll c1782tlr (by decide +kernel) c1782tll_closed c1782tlr_closed
theorem c1782trl_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782trl.values = true := by
  decide +kernel
theorem c1782trr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782trr.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c1782trl c1782trr (by decide +kernel) c1782trl_closed c1782trr_closed
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 829295277
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bccd000b0f100c300c03c4ccd
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0fe3f0bfc203f83f3
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 829295297
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c23337ccd0f080f100c300c30c70f1
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcc033ff080fec3f83f3
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 829295337
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccd0f080fec0300f100c0c3000300cd
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 829295357
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3c203f80f100c300c30c4ccd
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 829295377
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008002c008c02c3c4ccd00c300c03c7ccd
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fecf08fc2ff0b0fe
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 829295437
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc0f00f100c0c3000f30f1
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fecf08fc2ff0b0fe
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 829295457
noncomputable def c1789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ccdf3340f100c303c30c70f1
noncomputable def c1789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0fe3f0bfc203f83f3
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1789t⟩
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tl.values = true := by
  decide +kernel
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789tr.values = true := by
  decide +kernel
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 829295477
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02f334002c00b0f100c303c03c4ccd
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fecf08fc2ff0b0fe
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 829295537
noncomputable def c1791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ff8fcd0fc4ccd0f343c2
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 829295557
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0fcc3c23334fcd03f80f133c70fc00c303ccff0ff1
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 2109319217
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cff3ffcc3f303fb0fecfccfc20f0b3c2333403003c70f1f337fc2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 8509319217
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0fe0fcc00f0334ccd00c0c3003c43c2
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 14909319217
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08ccdf3343c2c3c40cd00c0c3003c70cd
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3ff080fec3fb3f3
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 21309319217
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ccd0f34ff000c0cf00fc00f1
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f03f83fe0fcc0ff
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 829375297
noncomputable def c1797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c233f7cfd0f080f100c3c0c30c70f1
noncomputable def c1797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033ff080fec3f83f3
noncomputable def c1797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1797tl c1797tr
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1797t⟩
theorem c1797tl_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tl.values = true := by
  decide +kernel
theorem c1797tr_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797tr.values = true := by
  decide +kernel
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1797tl c1797tr (by decide +kernel) c1797tl_closed c1797tr_closed
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 829375337
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f43c203fbc0c00c000c30300f1
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 829375477
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3f4002c00b0f100c3c3c03c4cfd
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fecf08fc2ff0b0fe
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
noncomputable def c1800M : Machine 4 := unpackMachine4 829375537
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0fe0ff8ffd0fc4cfd0f0bffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 14909399217
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0f080fe0fcccfd00c3c3003c7cfd
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 829415437
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f3f3f40f133f43c23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 2237287457
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf080f100c303c30c70f1
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fff3333f3f303fb0fe0fccff3
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 3517295217
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fff3333f3f3c3f83f33fcffc2cf08fc2c03403003c70f10f080fe
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 3517335217
noncomputable def c1805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333c0cd0f080fe03c700d00c0c300cc330d
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  decide +kernel
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 3517415217
noncomputable def c1806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3f3333c0fecff43c20ffb0fd0fc703d3fc003033c03f003c43fd
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1806t⟩
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  decide +kernel
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 8637287397
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3c203f8033f03030c00c000c30300f1
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303fc0ffc3c3f33ccff33f3cc00f
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 15037287237
noncomputable def c1808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc333300c00c30300033c0c
noncomputable def c1808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cf1f3c40f1cf30fccff330f1
noncomputable def c1808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1808tll c1808tlr
noncomputable def c1808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cff8ffefffb0fe3f0bfc203f83fe
noncomputable def c1808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff3fcfff333fc3ff
noncomputable def c1808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1808trl c1808trr
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1808t⟩
theorem c1808tll_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tll.values = true := by
  decide +kernel
theorem c1808tlr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tlr.values = true := by
  decide +kernel
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1808tll c1808tlr (by decide +kernel) c1808tll_closed c1808tlr_closed
theorem c1808trl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808trl.values = true := by
  decide +kernel
theorem c1808trr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808trr.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1808trl c1808trr (by decide +kernel) c1808trl_closed c1808trr_closed
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 15037287277
noncomputable def c1809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2c0083c2cf0b0f100c3c0c03c4002
noncomputable def c1809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffff333ff3f303fb0fe0fccff3
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  decide +kernel
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 15037287297
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfecf08fc2ff0b0f100c3c0c03c43c2
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3c0ccc33f0cf3f3
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 15037287337
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0f080fe0fcfc0c00c000c30300f1
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 15037287477
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c00bc020f0b0f100c3c3c03c4002
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3ff080fec3fb3f3
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 15037287497
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc3c200c3c3c03c40fe
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 15037287537
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc0fe0fc43c20ffbffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 15037287577
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33f83fe0fcc3c2fff00f1f3f0030f0f0cfc3ff00fe
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 15037287597
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff03f83f303c4030f0f03c2
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 21437287397
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff83f10f080fe0f30fcc00c00f033300f1
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fc33f33cc3f33fcff3f
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part187
