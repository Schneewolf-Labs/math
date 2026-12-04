import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c1732M : Machine 4 := unpackMachine4 1166625257
noncomputable def c1732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc0cf000c0c30f0c3cf0
noncomputable def c1732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3370c13f33001030700d
noncomputable def c1732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1732tll c1732tlr
noncomputable def c1732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cb3323cc8c32cf34fcd00c8332
noncomputable def c1732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303cc30e0fcb3f2003b30e
noncomputable def c1732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1732trl c1732trr
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1732t⟩
theorem c1732tll_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tll.values = true := by
  decide +kernel
theorem c1732tlr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tlr.values = true := by
  decide +kernel
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1732tll c1732tlr (by decide +kernel) c1732tll_closed c1732tlr_closed
theorem c1732trl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732trl.values = true := by
  decide +kernel
theorem c1732trr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732trr.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1732trl c1732trr (by decide +kernel) c1732trl_closed c1732trr_closed
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 1166633257
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cb00cdc00cbc0c1c0304c0c100334c0013cc33f30c0cc3000300c0c0300cccc3000c1
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c333c0cccc333000cc000ec003803333f3c83cf2cf3c8ccf2033cb0cf2f33cbfcf2
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 1166705257
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f700103070c1f030ccc00c0c303033ccc
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cf3f23fcbff233cbcf200c80f2c3c83f2
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 1166609277
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd03304c0cdcf33330cc0f33000c1cc03333300c0300330000c330300ccc030cc
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3c03cc0cf3c00ccc30e000cc00f330038c3f200038c0f2300c800f200fc8030e
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 1166617277
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3c800ec0c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 1166705277
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4ccc00c0c303033ccc
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc800ec03b3f203cb0f20fc8ff2
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 1166609437
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcf0cfc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f30c383f20038033ff343cd3f34ccdfff00c1f3340f2
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 1166689437
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3303c800e33f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 1166609457
noncomputable def c1740tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf3333c00cf03c3ccf0f0c33c0c0f333303ccc00330000c330300ccc3303c
noncomputable def c1740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc13f3040cc1cc304f0c10f304f301003073cfccc3f03cfc3c00430c1
noncomputable def c1740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1740tll c1740tlr
noncomputable def c1740trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf33c803f2303cbc032003cbc0f20f334cccdf3337c0cd3cc34c0cd033373ccd
noncomputable def c1740trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3c33cc00f3000cf0033c03cc030e30c38c00ef0fc8000ef003bc30e
noncomputable def c1740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1740trl c1740trr
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1740t⟩
theorem c1740tll_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tll.values = true := by
  decide +kernel
theorem c1740tlr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tlr.values = true := by
  decide +kernel
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1740tll c1740tlr (by decide +kernel) c1740tll_closed c1740tlr_closed
theorem c1740trl_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740trl.values = true := by
  decide +kernel
theorem c1740trr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740trr.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1740trl c1740trr (by decide +kernel) c1740trl_closed c1740trr_closed
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 2) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 1166617457
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c3030f0301
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f2003b032c3040cdc3340f2
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 1166625457
noncomputable def c1742tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcf0f0cfcf3f0ff0ffc0cf000c0c30f3c0c3c
noncomputable def c1742tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcdc0c83cdcf34fcd03370cd03070c1f037ccd
noncomputable def c1742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1742tll c1742tlr
noncomputable def c1742trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc800e0fcb3f23fcb0f233cbf32ccc8f3203cbcf2
noncomputable def c1742trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f33c3bf0ef03830ecc38033
noncomputable def c1742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1742trl c1742trr
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1742t⟩
theorem c1742tll_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tll.values = true := by
  decide +kernel
theorem c1742tlr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tlr.values = true := by
  decide +kernel
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1742tll c1742tlr (by decide +kernel) c1742tll_closed c1742tlr_closed
theorem c1742trl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742trl.values = true := by
  decide +kernel
theorem c1742trr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742trr.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1742trl c1742trr (by decide +kernel) c1742trl_closed c1742trr_closed
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 1166689457
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x380033f00c833fd0fff400f2003040ffc3c004f3f0000c330300c0f3c0fd
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 1166609477
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf200380f2f337c3233c80c13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 1166617477
noncomputable def c1745tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ad9d69b8aaea01da6e010a80769b8aaeb675a6e2aba800058c00000000602ab38000180cece000060004c8000da4
noncomputable def c1745tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806abada765cc042b69d9732abad9d65cc042b69da6e2aba80765cc042a01d973010ad9d65cc
noncomputable def c1745tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936376093112) c1745tlll c1745tllr
noncomputable def c1745tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ada7672daaeb6759cb410ad9d672daaeb69d9cb6aba807672d5d56000ec761558003b1d2676000ec7410a807672d
noncomputable def c1745tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d573b3ad56155baceb550020eb3ad540080eceb55000169da1057558eceb5585563b3ad55755baceb55
noncomputable def c1745tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94201921) c1745tlrl c1745tlrr
noncomputable def c1745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94201873) c1745tll c1745tlr
noncomputable def c1745trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2155ced3b558556eb4ed540083ad3b555d573b4ed540080ed3b5500213b3ad557558ed3b5585563b4ed55755bad3b55
noncomputable def c1745trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8556000eb680020009cb25d56000eb6899d800038200083b3ad9404c807676d5d560000e08002000060e
noncomputable def c1745trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2230139733) c1745trll c1745trlr
noncomputable def c1745trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17558ed3ada5d573b3ab6a155ceceada00213b3ab6a155baceada85563b3ab680080eceada5d56eb3ab680083aceada
noncomputable def c1745trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118000120e155ced3ada00213b4eb680083ad3ada00203b4eb69755bad3ada8556eb4eb69755ced3ada
noncomputable def c1745trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709510874) c1745trrl c1745trrr
noncomputable def c1745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514723034) c1745trl c1745trr
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290776599381) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x169daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 9 3 5 0x133b01320856aba80108556baac0020000), c1745t⟩
theorem c1745tlll_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlll.values = true := by
  decide +kernel
theorem c1745tllr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tllr.values = true := by
  decide +kernel
theorem c1745tll_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936376093112) c1745tlll c1745tllr (by decide +kernel) c1745tlll_closed c1745tllr_closed
theorem c1745tlrl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlrl.values = true := by
  decide +kernel
theorem c1745tlrr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlrr.values = true := by
  decide +kernel
theorem c1745tlr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94201921) c1745tlrl c1745tlrr (by decide +kernel) c1745tlrl_closed c1745tlrr_closed
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94201873) c1745tll c1745tlr (by decide +kernel) c1745tll_closed c1745tlr_closed
theorem c1745trll_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trll.values = true := by
  decide +kernel
theorem c1745trlr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trlr.values = true := by
  decide +kernel
theorem c1745trl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2230139733) c1745trll c1745trlr (by decide +kernel) c1745trll_closed c1745trlr_closed
theorem c1745trrl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trrl.values = true := by
  decide +kernel
theorem c1745trrr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trrr.values = true := by
  decide +kernel
theorem c1745trr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709510874) c1745trrl c1745trrr (by decide +kernel) c1745trrl_closed c1745trrr_closed
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514723034) c1745trl c1745trr (by decide +kernel) c1745trl_closed c1745trr_closed
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290776599381) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 1166625477
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf23337ccdf0c8cfcf3f0c3c00c3c30f0f00c1
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3fc38033c0cfc0e0c3bff20fc8ff20038f0e
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 5006561537
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330033c00f20003803ce003f000c1000c003f00c0f00fc1
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 10126561537
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00cf003c8000e00f38030100304303c000c003f0003f00fc1
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 15246561537
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003fc00f20003803ce003f000c1000c003f00c0f00fc1
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 1166609557
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ffc0304f3c00c033030f0cfc
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e03c83f20038033
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 10126561597
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00e00cc0c100c0c3c0c040f2
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 1166769437
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc30e00cc33303c83f233343cd3f3400e
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 1166849337
noncomputable def c1753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf43cc00c033003300c1
noncomputable def c1753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc30e03c83f20038033
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1753t⟩
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  decide +kernel
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 1166849357
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f200380c100c00cc0c04c3d
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 1166849377
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4cc1f3040c100c00ccc3330c1
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc00ec0380f2ccc8f32fccb0f2
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 1166849437
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f20038cfdfff00c130f7cfd
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 2446857217
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803330f40fd00c00c10f040f2
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 15246857217
noncomputable def c1758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0f200380ce0f04c3d00c0c3003040fd
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1758t⟩
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  decide +kernel
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 8847041457
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203070c1330703c00c303000f0c01
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00ccc33003c0cec3c800ec03b0ce
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 15247113217
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf34fff00030430cd0cfc0f3f0000c0f0300c3c03ff0
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc303f00cfc0f3f0003800330ff3400f2033c80f33
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 2) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 2447361257
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00330003c00ce003c8000e00f380fc10030403c1000300030003c003f0000040032
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 2447361477
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f040fc1c3f0700c1c0ff000c13030700fc000f000fcc0fc00030c00c003f030fc003fc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033cc00f0033c0033c0f38c3ce300cc30cec0038300e0c3c83032003cb00f20003803ce
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 2) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 2447361497
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0033c00330033803ce0c0cc0fc1003c8003c000c003f000304000e
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 3727369217
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c000e00f38003303f04000d000c003f00030400f2
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 2) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 3727457217
noncomputable def c1765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd00f40c10f04c3d30043f00004cf000c00f0f3c3c01
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cc0ce0f3800f03c8032c0c8ffdf3f43fdfff400e
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1765t⟩
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  decide +kernel
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 3727473217
noncomputable def c1766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004ff000043f000c00f0c3c33f0
noncomputable def c1766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4fc1c3043c1cf0403d
noncomputable def c1766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1766tll c1766tlr
noncomputable def c1766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33b0f2cff403203c800e
noncomputable def c1766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cc0f00ccc33003c0cf
noncomputable def c1766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1766trl c1766trr
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1766t⟩
theorem c1766tll_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tll.values = true := by
  decide +kernel
theorem c1766tlr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tlr.values = true := by
  decide +kernel
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1766tll c1766tlr (by decide +kernel) c1766tll_closed c1766tlr_closed
theorem c1766trl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trl.values = true := by
  decide +kernel
theorem c1766trr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766trr.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1766trl c1766trr (by decide +kernel) c1766trl_closed c1766trr_closed
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 15247361297
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033003fc03ce0c3c8000e000cc00c103f04300c000c003f000f3000f2
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 15247361337
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003fc00f20003803ce0c03000c1000c003f0000300fc1
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 2) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 15247361377
noncomputable def c1769t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000e00f380033003040fc1000c003f00c03000f2
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1769t⟩
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 2) c1769t.values = true := by
  decide +kernel
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 15247361537
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33003fc00f20003803ce003f000c1000c003f00c0f00fc1
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 2) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 15247361597
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000e00f380033003040fc1000c003f00c0f000f2
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 16527377217
noncomputable def c1772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3001cfc0ff00004cf000c00f0c3c03f0
noncomputable def c1772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400dc0373c103070c10f04fc1
noncomputable def c1772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1772tll c1772tlr
noncomputable def c1772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cb03203cb3cdc334ccd0f34fcd
noncomputable def c1772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03ff3ce033b0ce0f38033
noncomputable def c1772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1772trl c1772trr
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1772t⟩
theorem c1772tll_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tll.values = true := by
  decide +kernel
theorem c1772tlr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tlr.values = true := by
  decide +kernel
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1772tll c1772tlr (by decide +kernel) c1772tll_closed c1772tlr_closed
theorem c1772trl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trl.values = true := by
  decide +kernel
theorem c1772trr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trr.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1772trl c1772trr (by decide +kernel) c1772trl_closed c1772trr_closed
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 16527385217
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd3f043c1cf04c0d0304ff030043f000c0cf0cfc30c1
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc3cecf3803f033800ec0380f23f37032c3cb0ce
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 16527417217
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c04c0100070010c043f0cfc30f000c00f033c0ff0
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd303430dcc34fc100343c1c304cc1cf0700d
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300e0c3b3f2c3c83f20038332ccc8032cf34fcdc0c80f2
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0fcc03f0cfc0330ccc3ce033b0cecf380f3
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 16527425217
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc000e00f38003303f04300d000c003f00030400f2
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 2) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 16527433217
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11403b79f48af9dbc86922bf36f21a48aacdbcd6522aa00034948aa9dbcd6522be00021a400065e320122bf36cdb00000000320122be001db0000000001800001ccbc600000013769022be76cdb0000026ed201
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x450009adf0114006bf5c045379afd7000936f32ac0450000483000876f32ac0453799abf57e003b67c80020009baa000804dd4d8002732f50e57e00000e08002000050e0000de65e495f8366d9f2
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18579119741) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9b7876f1bcc81379b6676cf997b66d01da00240038000), (unpackWindows 4 3 5 0x22be02280020000), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 2) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18579119741) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 16527457217
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd0f04c3df0f4c01f007cf000c0cf00fc00c1
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3ce00cc03f03c800e3ff7ffdc0c80ce
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 16527473217
noncomputable def c1778tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c307ff03007c010fc33f000c0cf0f3c0ff0
noncomputable def c1778tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd30f7c3dcf04fc1ff04cfd
noncomputable def c1778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1778tll c1778tlr
noncomputable def c1778trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf38ccef3383ce00380cec0c80f2c3cb0ce
noncomputable def c1778trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03fc0fccff
noncomputable def c1778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1778trl c1778trr
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1778t⟩
theorem c1778tll_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tll.values = true := by
  decide +kernel
theorem c1778tlr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tlr.values = true := by
  decide +kernel
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1778tll c1778tlr (by decide +kernel) c1778tll_closed c1778tlr_closed
theorem c1778trl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778trl.values = true := by
  decide +kernel
theorem c1778trr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778trr.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1778trl c1778trr (by decide +kernel) c1778trl_closed c1778trr_closed
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 16527497217
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d03f4cfd30040c100c0cf00fc03c1
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0cec0c80f200383ce
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 16527505217
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd30040c100c0cf00fc03c1
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0ce03c83f200383ce
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 16527513217
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd30040c100c0cf00fc03c1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f300fc0ff03383ce03c83f20038033
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 17807361237
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff000ccc0330c03830f20003803ce03f0403cc00304000c000c003f00033000f2
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 17807361277
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c80fc10c0c803cc000c003f00033000c1
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc033000fc03ce00038300e003380033
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 17807361297
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033003fc03ce00038300e000cc0fc1003c803cc000c003f00030430f2
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 17807361377
noncomputable def c1785tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf300ccc3333000cc000c00cf000fc0c0cc
noncomputable def c1785tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc83032cc0c803c103f30cfcc003040fc1
noncomputable def c1785tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1785tlll c1785tllr
noncomputable def c1785tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c830f2cc3cb3f32cccc80f320fcc800f2
noncomputable def c1785tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc38300ecc03b3ff20cfcb33f20ffc8000e
noncomputable def c1785tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1785tlrl c1785tlrr
noncomputable def c1785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1785tll c1785tlr
noncomputable def c1785trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3380cce0f33830ce0fc3b3f0e0033b30ce
noncomputable def c1785trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc0033300cc3fce0cf3b33ce03f3b3fce
noncomputable def c1785trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1785trll c1785trlr
noncomputable def c1785trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcccff303fc0cff00ffccf3f30cfc0f3f300fcc3f333fcc003f00cfc00ff
noncomputable def c1785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1785trl c1785trr
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1785t⟩
theorem c1785tlll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlll.values = true := by
  decide +kernel
theorem c1785tllr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tllr.values = true := by
  decide +kernel
theorem c1785tll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1785tlll c1785tllr (by decide +kernel) c1785tlll_closed c1785tllr_closed
theorem c1785tlrl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlrl.values = true := by
  decide +kernel
theorem c1785tlrr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlrr.values = true := by
  decide +kernel
theorem c1785tlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1785tlrl c1785tlrr (by decide +kernel) c1785tlrl_closed c1785tlrr_closed
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1785tll c1785tlr (by decide +kernel) c1785tll_closed c1785tlr_closed
theorem c1785trll_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trll.values = true := by
  decide +kernel
theorem c1785trlr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trlr.values = true := by
  decide +kernel
theorem c1785trl_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1785trll c1785trlr (by decide +kernel) c1785trll_closed c1785trlr_closed
theorem c1785trr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785trr.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1785trl c1785trr (by decide +kernel) c1785trl_closed c1785trr_closed
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 2) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 17807361397
noncomputable def c1786tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8888000b1e0008001e68800262af40e000079b4804002000040e00013c55e480444d73c440000000c80400000f36900000000060000062af180011003cf11000055e3201
noncomputable def c1786tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x111b00f35e3446d35cd78c0444f158bf000879e2a8c0022e78aa30110001e33c888ae6b9da01100000e0c88880079da222279e2d58888ae78b56222279ae76911b0000383
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537867318) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x173c1e789e2b35cc079e2af5cd679ac0038000), (unpackWindows 4 3 5 0x222202200020000), c1786t⟩
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  decide +kernel
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537867318) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 17807361477
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c80fc1cc0c800f200ff0c3fc000c003f0303f000c1
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0033300ccc03f0c33b30ce00038300ecc03803ce
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 2) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 17807361497
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cbf0f203f0400f20c3c8f3fcfcff003fc000c003f00cff000c1
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ffc033003fc30ff00f3800330c038f00efc038c033
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 17807361557
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033003fc03ce00038300e000cc0fc1003c803fc000c003f00030430f2
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 17807361577
noncomputable def c1790tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc130ff00ffc33ff0c0fc000c003f003fc003fc
noncomputable def c1790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2ccfc80ff20ffcb30f2cc0c800f20c3c833f2
noncomputable def c1790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1790tll c1790tlr
noncomputable def c1790trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce0cf3b33ce03f3b30ce0c03b300e0c33803ce
noncomputable def c1790trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffc00ff000ccc033300fcc0ff
noncomputable def c1790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1790trl c1790trr
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1790t⟩
theorem c1790tll_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tll.values = true := by
  decide +kernel
theorem c1790tlr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tlr.values = true := by
  decide +kernel
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1790tll c1790tlr (by decide +kernel) c1790tll_closed c1790tlr_closed
theorem c1790trl_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790trl.values = true := by
  decide +kernel
theorem c1790trr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790trr.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1790trl c1790trr (by decide +kernel) c1790trl_closed c1790trr_closed
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 2) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 17807361597
noncomputable def c1791tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7cc5c00001c0800000000c40100001b4c3100400002594440189f3000078570010a0096615c0000000000c00000085b4c3000000002594441c3d40001e17c
noncomputable def c1791tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x429725985c6e29770785b88f8000400964a465dc3c00095198429700001c260001000002838000485b4ca0e00001985b4c4800040002592a
noncomputable def c1791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269513492793090) c1791tll c1791tlr
noncomputable def c1791trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1c3d400001f27004280000240ca5dc0000090389f3000005c7dc89f0001cc865dc88785b89f9c8a21e16e27e8a288785b89fa289f0001cc86
noncomputable def c1791trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa5dc00964f875dc8801e17dbdc8a200785f6f8a28801e17dbd770f00785b537227c01e16cce289f00785b3300429985b5d3c010a00025767
noncomputable def c1791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17810610987) c1791trl c1791trr
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73216307648882) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x2598401e16616c025985b4c00090001c0000), (unpackWindows 13 3 6 0x228a27228977228a27dc89f29770429770f51770f89f30010a000100000), c1791t⟩
theorem c1791tll_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tll.values = true := by
  decide +kernel
theorem c1791tlr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tlr.values = true := by
  decide +kernel
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269513492793090) c1791tll c1791tlr (by decide +kernel) c1791tll_closed c1791tlr_closed
theorem c1791trl_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791trl.values = true := by
  decide +kernel
theorem c1791trr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791trr.values = true := by
  decide +kernel
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17810610987) c1791trl c1791trr (by decide +kernel) c1791trl_closed c1791trr_closed
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 2) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73216307648882) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 2447521217
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce00cc0f200c00c10f0400e
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 3727521217
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f0403200c000103040f2
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 15247537217
noncomputable def c1794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc00e00c80f203383c1003400100c0c3003040cd
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1794t⟩
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  decide +kernel
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 15247545217
noncomputable def c1795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040cd00c0c3003040f2
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1795t⟩
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  decide +kernel
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 15247553217
noncomputable def c1796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040cd00c0c3003040f2
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1796t⟩
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  decide +kernel
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 15247577217
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fc0f200380ce03043c100c0c300c040cd
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 15247593217
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd03f3400c100f0400cd0f3c033f0000c030300c3c03ff0
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f33000fc033f033380033033c8000e003380333
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 2) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 15247617217
noncomputable def c1799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc1ff07cc10f073c103070c100c0c30f004cc1
noncomputable def c1799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300ff00e033b0ce03cb0f203f70fdc0c800e
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1799t⟩
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tl.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799tr.values = true := by
  decide +kernel
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 15247625217
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff4fc103f70fdc3043c100c0c3003073c1
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fccce00cf03330380cec3c8cf2003b0ce
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 1) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 15247633217
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f03380f2003803333f43c103f7c3000c0c300307cfd
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 15247657217
noncomputable def c1802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040fd00c0c3003040f2
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1802t⟩
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  decide +kernel
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 16527521217
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070c100c0c010304cc1
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce00cf00e03cb0f200380ce
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 17807569217
noncomputable def c1804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd0f073c13f040c1c30733000c03303cc0cc1
noncomputable def c1804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0ecfc8ff2003b0f233c8f32cf34c3203c83f2
noncomputable def c1804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1804tll c1804tlr
noncomputable def c1804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf3333f38033c0cccce0f380cecc38f0ec33b3ce
noncomputable def c1804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fc3cc3f3cfcc33f
noncomputable def c1804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1804trl c1804trr
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1804t⟩
theorem c1804tll_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tll.values = true := by
  decide +kernel
theorem c1804tlr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tlr.values = true := by
  decide +kernel
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1804tll c1804tlr (by decide +kernel) c1804tll_closed c1804tlr_closed
theorem c1804trl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trl.values = true := by
  decide +kernel
theorem c1804trr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804trr.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1804trl c1804trr (by decide +kernel) c1804trl_closed c1804trr_closed
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 17807649217
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c8c3203c83fd03f70fdcff73c1c3043c13fc00300fc33f00304fc1
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fc0cc03f03fcfce0f3b3cec33800e30380ce3338033
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
