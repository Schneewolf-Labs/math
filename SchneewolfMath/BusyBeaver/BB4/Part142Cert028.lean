import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1687M : Machine 4 := unpackMachine4 8556643237
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0f3333cc3ef3cbff23cf83320f07c320c3003003c03f00307f32
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 8556643257
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80f3fccbc320cc80c100c030c0f07cf2
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 8556643277
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ecfcbff2f3c80f2c3c83f20cc80c1f0c8f0c00c030cfc33f32
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cff3ffcfccf03ccffefff8cfe3cfbf3ef3f83f3
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 8556643297
noncomputable def c1690tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ccfc300f0cc3c30cf0c30c30330c000c0030cc0c33330c
noncomputable def c1690tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f8f0f2fc3c8303e00ccb0332c0304f032fc0c8c332
noncomputable def c1690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1690tll c1690tlr
noncomputable def c1690trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf3333cf00f3303cc0cf30c3fb30fe0ccfb333e3ccf800f3
noncomputable def c1690trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3cf0cf0cf3f33cf30fcc30cfcf3cc03f3c0fcf30cf
noncomputable def c1690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c1690trl c1690trr
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1690t⟩
theorem c1690tll_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tll.values = true := by
  decide +kernel
theorem c1690tlr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tlr.values = true := by
  decide +kernel
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1690tll c1690tlr (by decide +kernel) c1690tll_closed c1690tlr_closed
theorem c1690trl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690trl.values = true := by
  decide +kernel
theorem c1690trr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690trr.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c1690trl c1690trr (by decide +kernel) c1690trl_closed c1690trr_closed
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 8556643337
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cc332fcc80c100c030cf0cbcf2
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 8556643357
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccf30fbcf2ffc8f3e0cc8032f0c800100c030c0307f32
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 8556643377
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3cfbff230f80f3fccbc320cc80c100c030c00cbcf2
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 8556643397
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f32f0c83323cc80c100c03300c30c32
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0cf333c033ffc8c3e3cf80f3
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 8556643457
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc320ccbf320304cc100c03300cf0fc1
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03ccccf0f3c33e3fcbff230f8f3e
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 8556643477
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8332fcc80c100c03300cf3c32
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cf3e3fcbff230f80f3
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 8556643497
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3efccbcf2ffc80c1f0c8f3c00c033cfcf0332
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfffccccff33ccf3f3cfffefcfbcfe03ccff3
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 8556643537
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccf30fbcf2ffc8f3e0cc83c1f0c833c00c00f00307f32
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 8556643557
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cc332fcc80c100c033cf0cbcf2
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 8556643577
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbcf2fcc80f2ffc80c1f0c8f3c00c033cfcf0332
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf0fccccff33cffefff8cfefcf80fef3f80f3
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 8556643597
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cc332fcc80c100c033cf0cbcf2
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 9836691217
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf3effc8c3e03cc332fcc830d00c00c1f0cbcf2
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 9836771217
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf03ccccf30fbcf2ffc8f3e0cc833df0c80c100c00f00f07f32
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 14956643337
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307f0cf333c0c00c000c3030f0c
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0f333fcc3e0ccbf32f3c8f3e
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 14956643537
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcfcf0cfc00c03f0f0f3cfc
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcf3e03cccfff3cbff2f0c8332fcc8c3e
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 21356643237
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040cc0f300c10fc000c00c033003c030c
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3cf80f333ffff20ccbf32f3c8c3e
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 21356643277
noncomputable def c1707tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcccff300fccc3f30cfcc30f3033cc000c003ccc0f3333cc
noncomputable def c1707tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f8f0f2fc3c8303e00ccb0332c0304f032fc0c8c332
noncomputable def c1707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1707tll c1707tlr
noncomputable def c1707trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fe30ff830fecc3f803fe003fb00fe0ccfb333e3ccf8c0fe
noncomputable def c1707trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cffcf0ff0cfff33ffcf3cc30ffc33ccccf30f3cf30ff
noncomputable def c1707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1707trl c1707trr
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1707t⟩
theorem c1707tll_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tll.values = true := by
  decide +kernel
theorem c1707tlr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tlr.values = true := by
  decide +kernel
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1707tll c1707tlr (by decide +kernel) c1707tll_closed c1707tlr_closed
theorem c1707trl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trl.values = true := by
  decide +kernel
theorem c1707trr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trr.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1707trl c1707trr (by decide +kernel) c1707trl_closed c1707trr_closed
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 21356643297
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc80c100c03f00f303c1
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0f3ffc8c3e3cf80ff
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 21356643337
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80f3fccbc320cc83cc00c03300307cf2
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 21356643357
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff30fbcf2ffc8f3e0cc8032f0c830100c03cc0307f32
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 21356643377
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3effc8c3e03cc332fcc80c100c03ccf0cbcf2
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 21356643397
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0c8332fcc80c100c03f00f303c1
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03cccff0ffcf3e3fcbff230f8333
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 21356643477
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff230f8332fccbcf2fff00c100c03fc3ff3c32
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0f333ffcfff3f8ffe3cfbf3e33fbffe
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 21356643497
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3effc8c3e03cc332fcc80c100c03fcf0cbcf2
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 21356643537
noncomputable def c1715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff30fbcf2ffc8f3e0cc83c1f0c83fc00c03f00307f32
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  decide +kernel
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 21356643557
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80f3fccbc320cc80c100c03fc0f07cf2
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 21356643577
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f83f2fccbcf2ffc80c1f0c8ffc00c03fcfff0332
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0fcccfff3fcffefffbcfefcf8cfe0ff80f3
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 21356643597
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fbf32f0c8332f3cbffc03043fc00c03f03ff03c1
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff0fcccff0ffcffefff8cfe3cfbf3ef3f80f3
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 22636691217
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfbff230f80f3fccbc320cc80c100c03300f37cf2
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 22636771217
noncomputable def c1720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff03cccff30fbcf2ffc8f3e0cc83fdf0c80c100c03f00f07f32
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  decide +kernel
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 2159843257
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cf033ccf0cf3c3cc333efc0cff0f300ccbc032fc0cb0001000c3c00c00307f03e
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 2) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 2159843457
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fbf03200cc8c03ecc00400c1000c0c03cf00f0f032
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33cf0f30ccfb3033fc0cc0cf3
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 8559843237
noncomputable def c1723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333f03033c0c03c30f000c3030ccc03f0
noncomputable def c1723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccbfc1f0c8332f3043c1fc300c13304fc1
noncomputable def c1723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1723tll c1723tlr
noncomputable def c1723trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfcfefffbc330cf8f3effc8c3ef0fbf3e
noncomputable def c1723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0f33cfcf33fcff0f
noncomputable def c1723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1723trl c1723trr
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1723t⟩
theorem c1723tll_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tll.values = true := by
  decide +kernel
theorem c1723tlr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tlr.values = true := by
  decide +kernel
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1723tll c1723tlr (by decide +kernel) c1723tll_closed c1723tlr_closed
theorem c1723trl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trl.values = true := by
  decide +kernel
theorem c1723trr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723trr.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1723trl c1723trr (by decide +kernel) c1723trl_closed c1723trr_closed
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 8559843257
noncomputable def c1724tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33013c33f0cc007c0c00c0330303030c
noncomputable def c1724tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf20cc8f32fcc8c32c3043c1cf07c32
noncomputable def c1724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1724tll c1724tlr
noncomputable def c1724trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fffbc33fccff3e30fbc3e3cfbcfe
noncomputable def c1724trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cfffcfc0ffc3cccf
noncomputable def c1724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1724trl c1724trr
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1724t⟩
theorem c1724tll_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tll.values = true := by
  decide +kernel
theorem c1724tlr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tlr.values = true := by
  decide +kernel
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1724tll c1724tlr (by decide +kernel) c1724tll_closed c1724tlr_closed
theorem c1724trl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724trl.values = true := by
  decide +kernel
theorem c1724trr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724trr.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1724trl c1724trr (by decide +kernel) c1724trl_closed c1724trr_closed
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 8559843277
noncomputable def c1725tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c1c0cbc320c30f0c00c0c0cf033f0c
noncomputable def c1725tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ecfcbff230fbcf2fcc80f2c3c83f2
noncomputable def c1725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1725tll c1725tlr
noncomputable def c1725trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0cff3303ccffefcf8cfef3fbffe
noncomputable def c1725trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc0f0fccff3ffcff0f
noncomputable def c1725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1725trl c1725trr
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1725t⟩
theorem c1725tll_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tll.values = true := by
  decide +kernel
theorem c1725tlr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tlr.values = true := by
  decide +kernel
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1725tll c1725tlr (by decide +kernel) c1725tll_closed c1725tlr_closed
theorem c1725trl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725trl.values = true := by
  decide +kernel
theorem c1725trr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725trr.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1725trl c1725trr (by decide +kernel) c1725trl_closed c1725trr_closed
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 8559843297
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303e00307f03200cc8f30c000c0330cccc33f30c
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3c3cc0cf33c33cc0f30ccf8f033fc0cfc0f3
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 8559843337
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3effc8c3efccbc320ccbcf2fc3030c3c30c0c00c000cf0300c1
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc0ffc3fccff3cff3303cfffefcfbcfef0cfff3
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 8559843377
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f803e30fbcf20ccbf32ffc8032fc300c10c300303033c0c3c33c32
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0fffcfc0f333c0f33ccff3330cff3ef3fbffef0cfcf3
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 8559843397
noncomputable def c1729tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c30f0cfc30c0c00c03300033c0c
noncomputable def c1729tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf32f0c83323ccbcf2
noncomputable def c1729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1729tll c1729tlr
noncomputable def c1729trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fccc0f3f3cc033fcfbcfefffbc33
noncomputable def c1729trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cf303fc0ffc3cccf
noncomputable def c1729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1729trl c1729trr
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1729t⟩
theorem c1729tll_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tll.values = true := by
  decide +kernel
theorem c1729tlr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tlr.values = true := by
  decide +kernel
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1729tll c1729tlr (by decide +kernel) c1729tll_closed c1729tlr_closed
theorem c1729trl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729trl.values = true := by
  decide +kernel
theorem c1729trr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729trr.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1729trl c1729trr (by decide +kernel) c1729trl_closed c1729trr_closed
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 8559843457
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1fcf3c01fc0433c00c0c3cf0f0f3c
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffcbc32f304fc1ff04332
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1730tll c1730tlr
noncomputable def c1730trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0cff3303cfcfe0cf8f3efcfbffe
noncomputable def c1730trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f3fcfff3f03cccf
noncomputable def c1730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1730trl c1730trr
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730trl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730trl.values = true := by
  decide +kernel
theorem c1730trr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730trr.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1730trl c1730trr (by decide +kernel) c1730trl_closed c1730trr_closed
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 8559843477
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8ff2ffc8cf20ccbf32f3c80c13cf3f3cf0f00300cc0c3c0cf3c32
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03ff0ff33fcf3fccc0f3fff8f3efcfbcfef0cfff3
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 8559843497
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3ef3c8332fccbff20304f3cfcf3c3c00c0c3c0cf3c32
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fff3f03cccff3cc0f333cfc33f3fbffefcccff3
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 8559843537
noncomputable def c1733tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0cf0f3cfcf0c3c00c00f00fc3c3c
noncomputable def c1733tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320f07c320ccbffcf3f03fc3ff00c1
noncomputable def c1733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1733tll c1733tlr
noncomputable def c1733trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f3fbffef0ccf3effc8c3ef0fbf3e
noncomputable def c1733trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff3cfff3f03cccf
noncomputable def c1733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1733trl c1733trr
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1733t⟩
theorem c1733tll_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tll.values = true := by
  decide +kernel
theorem c1733tlr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tlr.values = true := by
  decide +kernel
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1733tll c1733tlr (by decide +kernel) c1733tll_closed c1733tlr_closed
theorem c1733trl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733trl.values = true := by
  decide +kernel
theorem c1733trr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733trr.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1733trl c1733trr (by decide +kernel) c1733trl_closed c1733trr_closed
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 8559843577
noncomputable def c1734tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf3f3c0307c3c00c003c30f033c
noncomputable def c1734tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cfbff2fcc80f2f3c8c3e
noncomputable def c1734tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1734tll c1734tlr
noncomputable def c1734trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccc0f3f3cfffe33fbcfe3ffbc33
noncomputable def c1734trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f303fc0f3c3cccf
noncomputable def c1734tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1734trl c1734trr
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1734t⟩
theorem c1734tll_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tll.values = true := by
  decide +kernel
theorem c1734tlr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tlr.values = true := by
  decide +kernel
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1734tll c1734tlr (by decide +kernel) c1734tll_closed c1734tlr_closed
theorem c1734trl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734trl.values = true := by
  decide +kernel
theorem c1734trr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734trr.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1734trl c1734trr (by decide +kernel) c1734trl_closed c1734trr_closed
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 8559843597
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3effc8c3efccbc320ccbcf2fcf033c3cf0c3c00c0330f0f00c1
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033fc0ffc3cccff3cff3303cfffefcfbcfef0cfff3
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 14959843237
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03efc307f03200cc800c1000c3c030fc030f0c1
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fc0cf33c3fcf0f33ccfbf33efc0cff0f3
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 14959843257
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fc30ff3c3fcf0f30ccfbf033033cc03323c0cbf032f000400303c033f00c00307f03e
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 14959843277
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0fffc3cff0333c3cc0cf3fc0fbf03200cc800c1000c3f00cf00c8333e
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 14959843297
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333efc0c80332fc0f800c1000c3300cfc0333032
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3ffc0ff3c3fc0cf3f00cff0333c3ccc0ff
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 14959843337
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf20307c320cc8f0cfc30c0c00c000cf033ccc
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcf333ffcfff0cff33f0f8f3efcf80f3
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 14959843377
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8332fccbcf2f3300c100c3c0cfc33c32
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffccc0f33cfbf3ef0cfcf3
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 14959843457
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fff0ff3c3cc333efc0cc0cf33c0fbf03200ccbf001000c3f03c00307f03e
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 14959843477
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8332fccbcf2f3f00c100c3c3cfcf3c32
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffccc0f33cfbf3ef0cfcf3
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 14959843497
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0fffc0ccf0f3033cc0332fc0f800c1000c3f03cfc0c8333e
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 14959843537
noncomputable def c1745tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b15b7adebc4d63d6f6eb1358827dbacac577cb7af00005f37ca40000000060000066f91808af60002671358e5bdbac
noncomputable def c1745tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ade09f5b722b7e5bd6dc8adfd6f5b722b7e6f96dc026adedf31009acfb7cc40013dbe6f522b7f6f96dc
noncomputable def c1745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960792411836) c1745tll c1745tlr
noncomputable def c1745trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48064a9e4d620001639358e6f958e4d63dbe563800000643820000000c8040005f232018ad20000e080006464382
noncomputable def c1745trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac573eddf9eb15df377e7ac56deddf9c09adf23893ac56000120c0000c87483026a000e24eb158007da7
noncomputable def c1745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313229470) c1745trl c1745trr
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960708943596) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x27deb7b96f7b7ce6f99f6ededef9b80139f5adeb6f96e46400c97c8c0018000), (unpackWindows 5 3 5 0x1354d6358ac0048000), c1745t⟩
theorem c1745tll_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tll.values = true := by
  decide +kernel
theorem c1745tlr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlr.values = true := by
  decide +kernel
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960792411836) c1745tll c1745tlr (by decide +kernel) c1745tll_closed c1745tlr_closed
theorem c1745trl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trl.values = true := by
  decide +kernel
theorem c1745trr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trr.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313229470) c1745trl c1745trr (by decide +kernel) c1745trl_closed c1745trr_closed
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960708943596) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 14959843597
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8332fccbcf2f3f00c100c3c3cfcf3c32
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffccc0f33cfbf3ef0cfcf3
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 16239851217
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03efc037f03200cc8f0c1000c3c03000307f0c1
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3fc0cf33c3fcf0f33ccfbf33efc0cff0f3
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 21359843237
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0f8c332f0cc80332c0307f032c0ccbf3ccccf30f3ccf03300030c0030c0cc0cf3000c1
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fffcf33c3ff3cf3f33cc3cf33f3cf0cf3fc3cc0cf3fc0cf333e3ccfbf33e3c3ccccf3
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 21359843277
noncomputable def c1749tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf30f3cc30f33c3cc0cf33c0cc00f3300cc000c000cc3033303cc
noncomputable def c1749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f8333ef0cc8003ec00f80332c0cc8f0320030700c1fc0c8c332
noncomputable def c1749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1749tll c1749tlr
noncomputable def c1749trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf0cf3fc0ccf0f3fc3ccc0fef03f800fe3ccfbf33ec03f83033
noncomputable def c1749trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ff303f0c3ff30ff3f3cffcf3f33cc3cf3cf3cc303f
noncomputable def c1749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1749trl c1749trr
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1749t⟩
theorem c1749tll_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tll.values = true := by
  decide +kernel
theorem c1749tlr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tlr.values = true := by
  decide +kernel
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1749tll c1749tlr (by decide +kernel) c1749tll_closed c1749tlr_closed
theorem c1749trl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trl.values = true := by
  decide +kernel
theorem c1749trr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trr.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1749trl c1749trr (by decide +kernel) c1749trl_closed c1749trr_closed
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 21359843337
noncomputable def c1750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc0c30f0cfc30c0c00c03300033c0c
noncomputable def c1750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8332fcc80c10f30fccff33c32
noncomputable def c1750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1750tll c1750tlr
noncomputable def c1750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfffef0cff3e30fbc3e3cfbcfe
noncomputable def c1750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff3cfff3f0fccff
noncomputable def c1750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1750trl c1750trr
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1750t⟩
theorem c1750tll_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tll.values = true := by
  decide +kernel
theorem c1750tlr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tlr.values = true := by
  decide +kernel
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1750tll c1750tlr (by decide +kernel) c1750tll_closed c1750tlr_closed
theorem c1750trl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750trl.values = true := by
  decide +kernel
theorem c1750trr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750trr.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1750trl c1750trr (by decide +kernel) c1750trl_closed c1750trr_closed
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 21359843377
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfbc3e0cfbff2fccbcf230fbc32ff300c10f300303333ccc3f30332
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfff3cc0f333cfc33f3fbffefcccff3
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 21359843397
noncomputable def c1752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c8ff2ffcbf320f07c320cc8cf2
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1752tll c1752tlr
noncomputable def c1752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30ccff3303cfffe3cfbf3ef3fbc33
noncomputable def c1752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3ff0fc33f3cfccff
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1752t⟩
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tll.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tlr.values = true := by
  decide +kernel
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752trl.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752trr.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 21359843477
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30fbc3ef3c8332fccbff20304ffcfff3cfc00c0cfc0ff3c32
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccff03cfc33fcccffe33fbcfefffbcf3
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 21359843497
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3ef3c8332fccbff20304ffcfff3cfc00c0cfc0ff3c32
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cff3303cfffefcfbcfef0cfff3
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 21359843537
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3cbff20cc83c1f0cbf32fff03fc3ff0cfc00c03f0f3f00c1
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccff03cfc33fccfcfe3cfbf3efffbcf3
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 21359843577
noncomputable def c1756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbffc03043fc00c0cfcf3f0ffc
noncomputable def c1756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cfbff2fccbcf20fc8c3e
noncomputable def c1756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1756tll c1756tlr
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3fffcfc3f33ffcf3fccc0f3fffbcfe0ff8ffef0cc3f3
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tll_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tll.values = true := by
  decide +kernel
theorem c1756tlr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tlr.values = true := by
  decide +kernel
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1756tll c1756tlr (by decide +kernel) c1756tll_closed c1756tlr_closed
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 21359843597
noncomputable def c1757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff3cfc00c03f033f03fc
noncomputable def c1757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2f0c8332fccbff2
noncomputable def c1757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1757tll c1757tlr
noncomputable def c1757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3303cfffe33fbcfe3ffbc33
noncomputable def c1757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffffcfc3ffcffcff
noncomputable def c1757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1757trl c1757trr
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1757t⟩
theorem c1757tll_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tll.values = true := by
  decide +kernel
theorem c1757tlr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tlr.values = true := by
  decide +kernel
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1757tll c1757tlr (by decide +kernel) c1757tll_closed c1757tlr_closed
theorem c1757trl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trl.values = true := by
  decide +kernel
theorem c1757trr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757trr.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1757trl c1757trr (by decide +kernel) c1757trl_closed c1757trr_closed
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 886339257
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c13304c0100c00f00330f01
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e3cf803e00f433d0cc8c3e
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 3446243297
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30f8f3e03cc0c100c800100c00cc0c04332
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 16246243297
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c13304c0100c00f00330f01
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fc33e0cc803e30f8f3e
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 886259437
noncomputable def c1761tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03c0c0f3303c3c0f0f0f0000c0f030fc0c3f0f0
noncomputable def c1761tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fc303f3c0fc0c3f000fccccf0f33cfccf300fc
noncomputable def c1761tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c1761tlll c1761tllr
noncomputable def c1761tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfc0f3f33cfc3f3f0ccfcfc3f00cfcc33f3ccfc
noncomputable def c1761tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cdf0034c0cdf0337000dc000400c1c0304c00d
noncomputable def c1761tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c1761tlrl c1761tlrr
noncomputable def c1761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c1761tll c1761tlr
noncomputable def c1761trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032fcf340032c00cb33cd3c337f0cd0cf34f3cd
noncomputable def c1761trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ecc0f8f03efc0fbc33200ccb033230cc8303e
noncomputable def c1761trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1761trll c1761trlr
noncomputable def c1761trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3f03cc30f3cc3cf00f33ccfbf33e003ccc0f3
noncomputable def c1761trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cf3cf33f3cfccf3033cf0cf3333cc3cf3
noncomputable def c1761trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258291) c1761trrl c1761trrr
noncomputable def c1761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c1761trl c1761trr
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1761t⟩
theorem c1761tlll_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tlll.values = true := by
  decide +kernel
theorem c1761tllr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tllr.values = true := by
  decide +kernel
theorem c1761tll_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c1761tlll c1761tllr (by decide +kernel) c1761tlll_closed c1761tllr_closed
theorem c1761tlrl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tlrl.values = true := by
  decide +kernel
theorem c1761tlrr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tlrr.values = true := by
  decide +kernel
theorem c1761tlr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c1761tlrl c1761tlrr (by decide +kernel) c1761tlrl_closed c1761tlrr_closed
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c1761tll c1761tlr (by decide +kernel) c1761tll_closed c1761tlr_closed
theorem c1761trll_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761trll.values = true := by
  decide +kernel
theorem c1761trlr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761trlr.values = true := by
  decide +kernel
theorem c1761trl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1761trll c1761trlr (by decide +kernel) c1761trll_closed c1761trlr_closed
theorem c1761trrl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761trrl.values = true := by
  decide +kernel
theorem c1761trrr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761trrr.values = true := by
  decide +kernel
theorem c1761trr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258291) c1761trrl c1761trrr (by decide +kernel) c1761trrl_closed c1761trrr_closed
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c1761trl c1761trr (by decide +kernel) c1761trl_closed c1761trr_closed
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 886267437
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04f3cffc0c3c03f3cf00fc3f3000c3c3033c0ff0
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff80f303fb0fe0ff8c3eccf83320f34fcdc0f8f3e
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 886291437
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc8c3e3cf83cd03f00c13334fcd
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 886299437
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x130f0f3c03f3cf000c3c30fcc3ff0
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf80320c34ccd3f34332
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 886307437
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3c3cf00f000c3c30fcc3cf0
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e3cf83320f04ccd3f34c3e
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 886339437
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c01fc04cfcfcf00fcf3f0c3cf0f3f3000c3c30f3c0f3c
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cfc3e0cc8c3e3cfbcfd3ff7f3df307c3d33f7ffd
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 886371437
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc3cf3f3c03f3ff030f3f3000c3c30f3c3c3c
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03cfffd0cc8c3e33f7cfd3ff3ffc0304ffd
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 886379437
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3e3cf8ffd0f04cfd0ff4332
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 886387437
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3c3cf3cf000c3c30fcc03f0
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3e0ff83320f04cfd3ff4c3e
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 886251457
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1cfc00fc03040f000c3030ccc30f0
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e3cf83323f04c0d3c34c3e
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 886267457
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff00fc33f3cfc0fc0ff000c0cf0f3c3ff0
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcdf034f0d03043c13037f0d
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbc3eccf8f3ecfcb03e0ccb332c3c8c3e
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3cffbffec3fbcfe0ff80f3
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 886331457
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1f307c0133f3cfcfc07c3cfcf3f3000c3c30f3c00fc
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03cfc3e0cc8c3e3cfbcfd3ff7f3df0f4f3d33f7ffd
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 886339457
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f33cf433230f80c1f307c0100c00fcfc04c3d
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 2166243497
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1cfc00fc03040f000c3030ccc30f0
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c33e3f0433230f8f3e
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 8566243497
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfcf0f033c00c003c30f0f3c
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230f8332fff00c1f0cbf32
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3303cccf330cfc33fcfbcfefff8f33
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffccc0ff03ff0f
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 16246243497
noncomputable def c1776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f8f3e03cc0c1f307c0100c00fcfc04332
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  decide +kernel
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 889451457
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80f330f833200f833e3304f01030433c00c003c30040cd
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 2169475217
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3cf3e0cc8c3e03cc0c10f040f000c03300fc00cd
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 889531237
noncomputable def c1779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33e3cf83323f040fd30f80c13030f0cc3c0030c0c3330cfc0cc1
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  decide +kernel
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 889531277
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30323ff7ffd33f7cc103f7cfd0307f0cf333c0c00c0c0c3c30cc1
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff303cff3ef3f8cf3ccfbc3e0cfb03ecccb0f230f8f3e
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 889531457
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbf010304f3c00c0c3cf007cc1
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 889539217
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80f303f433230fbcc130f7f0100c3c010304f3d
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 2169555217
noncomputable def c1783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0f3303c33e0cc8c3e3cf8fc10304cc1c3c0030c0c3330cfc00fd
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1783t⟩
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  decide +kernel
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 2175843257
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf0cc8c3e3cf8301030430c00c000c0004032
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 2175843457
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cf803e30f8f3e3304f01030433c00c003c3004332
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 3455851217
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3e0c343323cf80c10f040f000c03300fc000d
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 14975843257
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30f83323cc8f3ec3073010304f0c00c0c0cc004c32
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 14975843297
noncomputable def c1788t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff033fcc0f30ccf8c033033cf303200cc8330c000c3300c00307303e
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1788t⟩
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788t.values = true := by
  decide +kernel
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 14975843457
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0cc8c3e3cfbf010304f3c00c0c3cf007cc1
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 14975843497
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fc0cff033cff0333c3ccf0fffc0fbf03200cc8333c000c3f03c00304333e
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 16255851217
noncomputable def c1791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3e03ccc3e3c343320cf8fc10304cc1c3c0030c0c3330cfc0c0d
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1791t⟩
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  decide +kernel
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 2182243217
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0f3303c3320f04fc10c380c10fc33f003c0030c0c3330c3c0cc1
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 2185443217
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0c38fc10cc80f333073f0030733000c3030c3c03c1
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 2191843257
noncomputable def c1794tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc304f0c10030700c10c307c0f030033c030000c0c030303c30001
noncomputable def c1794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc380f0ec0c38c30e0cc3b033230cc8c032ccf04f3c100cc8030e
noncomputable def c1794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1794tll c1794tlr
noncomputable def c1794trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cc3cf3cc3cc0cf3c33cf00f3303cf3f0e33c383f0e003cc30f3
noncomputable def c1794trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33c330fccc3cf30f0c03f300f00fcf03f330fccf00f
noncomputable def c1794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1794trl c1794trr
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1794t⟩
theorem c1794tll_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tll.values = true := by
  decide +kernel
theorem c1794tlr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tlr.values = true := by
  decide +kernel
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1794tll c1794tlr (by decide +kernel) c1794tll_closed c1794tlr_closed
theorem c1794trl_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trl.values = true := by
  decide +kernel
theorem c1794trr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794trr.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1794trl c1794trr (by decide +kernel) c1794trl_closed c1794trr_closed
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 2) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 2191843457
noncomputable def c1795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf0700c10cf0733c1300f33001000c0c0f0f03c000c1
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ecfc3b0f0e33c3bcf0e3003bc00ec0cc8c332f0cc80f0e
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1795tll c1795tlr
noncomputable def c1795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cf0cf3333cfccf33c0cff033ffc3b00330c0cc0cf3
noncomputable def c1795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33f330f3cc3ff30f30fcfc3f3ff3cc03f3c0fcc330f
noncomputable def c1795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64755) c1795trl c1795trr
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1795t⟩
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tll.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tlr.values = true := by
  decide +kernel
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795trl_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trl.values = true := by
  decide +kernel
theorem c1795trr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795trr.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64755) c1795trl c1795trr (by decide +kernel) c1795trl_closed c1795trr_closed
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 2) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 2198243217
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c30e3f0433203cf3f0030733000c3030c3c0cc1
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 2201443217
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0f0cc8fc100c830e03073f0000733000c3030c3c0cc1
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 2204643217
noncomputable def c1798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0c380320cc80f333073f0030733000c3030c3c0fc1
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1798t⟩
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  decide +kernel
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
