import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c1587M : Machine 4 := unpackMachine4 877817357
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33000bc0200f80c100c0c0c000400d
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 877825357
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc0200f800d00c0c0c0304002
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 877833357
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33300bc0200f80c10034c0c00c000c0004002
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 877873357
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e0304030303003d
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 877897357
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e0304030303003d
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 877761377
noncomputable def c1592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c3303040303033c02
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  decide +kernel
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 3437761397
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00803e30cc0c100c0c0c0004002
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 4717761397
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc00200c0c0c0307c02
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 8557761397
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf00f8c3303040303033c02
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 9837761397
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00803e30cc0c100c0c0c0004002
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 11117761397
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc00200c0c0c0307c02
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 21357761397
noncomputable def c1598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc0c30f0cfc30c0c00c00f00033c0c
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc23c0bf023308c02f3300c10f07c02
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1598tll c1598tlr
noncomputable def c1598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cfc330ccc0fef0f833efcf8033
noncomputable def c1598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f33cfcf300ffc3f
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1598t⟩
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tll.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tlr.values = true := by
  decide +kernel
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trl.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trr.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 22637761397
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00f8c3303040303033c02
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 23917761397
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f833ef30bf02030803e0304f0cfc30c0c00c0330f033c02
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30ffcf300ffc3ffccfc333ccfcfe03f8cfe30cccf3
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 877817437
noncomputable def c1601tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03fcc0f0f03f3c0fc30000c0f030030c0f330
noncomputable def c1601tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd00304030d03c343f3c0c0f03c3c0ccf00c01
noncomputable def c1601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1601tll c1601tlr
noncomputable def c1601trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c23cc080f023fc08fc020cf343fcd3c0080302
noncomputable def c1601trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc3c330cccc0c3e3cf08ffc2000f83033
noncomputable def c1601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64706) c1601trl c1601trr
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1601t⟩
theorem c1601tll_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tll.values = true := by
  decide +kernel
theorem c1601tlr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tlr.values = true := by
  decide +kernel
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1601tll c1601tlr (by decide +kernel) c1601tll_closed c1601tlr_closed
theorem c1601trl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601trl.values = true := by
  decide +kernel
theorem c1601trr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601trr.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64706) c1601trl c1601trr (by decide +kernel) c1601trl_closed c1601trr_closed
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 877825437
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008ccdf337c3c00c3c3030f00c1
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 877889437
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f00803e33f7ffc0307cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 877809457
noncomputable def c1604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3030f3c3c0cc333000c0c30f0c0f30
noncomputable def c1604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc304cc1f307f013cf3f3cf0040c1
noncomputable def c1604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1604tll c1604tlr
noncomputable def c1604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb0c2f30803ef00b3023337ccdc00bf02
noncomputable def c1604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc330cfb33efcfbc33
noncomputable def c1604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1604trl c1604trr
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1604t⟩
theorem c1604tll_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tll.values = true := by
  decide +kernel
theorem c1604tlr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tlr.values = true := by
  decide +kernel
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1604tll c1604tlr (by decide +kernel) c1604tll_closed c1604tlr_closed
theorem c1604trl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trl.values = true := by
  decide +kernel
theorem c1604trr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trr.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1604trl c1604trr (by decide +kernel) c1604trl_closed c1604trr_closed
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 877817457
noncomputable def c1605tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x70013cf0c3cf0f3f3c3cc0330ccc0c3000c3030f0c3f30
noncomputable def c1605tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df03400d3307cc1c037f010307301f0043013c070c1
noncomputable def c1605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1605tll c1605tlr
noncomputable def c1605trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc080c20c0b002f00b302f3370cd3337f0dcc34f0d0334002
noncomputable def c1605trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccf3330cfc33fccc33eccfb03ef30803ef0fbf3e
noncomputable def c1605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1605trl c1605trr
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1605t⟩
theorem c1605tll_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tll.values = true := by
  decide +kernel
theorem c1605tlr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tlr.values = true := by
  decide +kernel
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1605tll c1605tlr (by decide +kernel) c1605tll_closed c1605tlr_closed
theorem c1605trl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605trl.values = true := by
  decide +kernel
theorem c1605trr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605trr.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1605trl c1605trr (by decide +kernel) c1605trl_closed c1605trr_closed
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 877825457
noncomputable def c1606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3c3cf003cc0f0c3cf0c0f3000c303030c3f30
noncomputable def c1606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdfc040c13007c013c070c1
noncomputable def c1606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1606tll c1606tlr
noncomputable def c1606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fbf02c30bcc20c0b302f337002f008f02
noncomputable def c1606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf3fcf8c330cfb33e3cfbc33
noncomputable def c1606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1606trl c1606trr
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1606t⟩
theorem c1606tll_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tll.values = true := by
  decide +kernel
theorem c1606tlr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tlr.values = true := by
  decide +kernel
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1606tll c1606tlr (by decide +kernel) c1606tll_closed c1606tlr_closed
theorem c1606trl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606trl.values = true := by
  decide +kernel
theorem c1606trr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606trr.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1606trl c1606trr (by decide +kernel) c1606trl_closed c1606trr_closed
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 877889457
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0cc30fdf0008f00200ff0f001000c0f0300c0f000c1
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 2) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 8557761537
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f033c3cf3f3c00f0c3c00c00f00fc3c3c
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbf02f30bfc203043c10ff0ffcfff3c02
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33f3f83fe0cfbf3e03fbffe
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 11117761537
noncomputable def c1609tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c03f030f00fc
noncomputable def c1609tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8c3ef0fbc02fff00c10f0403e
noncomputable def c1609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1609tll c1609tlr
noncomputable def c1609trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0cc3fefcf80fef3fbffe
noncomputable def c1609trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3fcfff3303cccf
noncomputable def c1609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1609trl c1609trr
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1609t⟩
theorem c1609tll_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tll.values = true := by
  decide +kernel
theorem c1609tlr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tlr.values = true := by
  decide +kernel
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1609tll c1609tlr (by decide +kernel) c1609tll_closed c1609tlr_closed
theorem c1609trl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609trl.values = true := by
  decide +kernel
theorem c1609trr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609trr.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1609trl c1609trr (by decide +kernel) c1609trl_closed c1609trr_closed
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 12397761537
noncomputable def c1610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f03fcfcf00fc33f0c3cf0f03f000c00f000f0f3c
noncomputable def c1610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ef0fbf02f30bfc2300bc02fff00c10f04f02
noncomputable def c1610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1610tll c1610tlr
noncomputable def c1610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fccfffe00cfcfefcf80fe0ff8c33
noncomputable def c1610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff03c30fffcc00f303cf0f
noncomputable def c1610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1610trl c1610trr
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610tll_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tll.values = true := by
  decide +kernel
theorem c1610tlr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tlr.values = true := by
  decide +kernel
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1610tll c1610tlr (by decide +kernel) c1610tll_closed c1610tlr_closed
theorem c1610trl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trl.values = true := by
  decide +kernel
theorem c1610trr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trr.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1610trl c1610trr (by decide +kernel) c1610trl_closed c1610trr_closed
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 14957761537
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff00ffc3c3f003fc0cff0f03c003f00ff0000c003f00c0f030fc
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc0ffe0c0cc30ff3c008003e3fff000c103f0403fe
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 2) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 17517761537
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1f00bffc0ff0ffc03040fc33f0c3c00c03f0f0f3cfc
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3ffffe30cfcfef0f80fe0ffbc33
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 18797761537
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc3300f80fe0ff8c3f
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 21357761537
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff803e03f8c330f043fc0304c3c00c03f003f3c02
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 23917761537
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cc0fe0ff8c3ff0080c10f04c3c00c03f003f003e
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 25197761537
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ffbc0200f80fe03f00c100c03f030f03c1
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff30cc3f330fccff
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 877809557
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c0203040cd333433c3cf0c3c00c0330f0f3f3c
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc333ccff330cfbf3ef30803ef0f8c33
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 877817557
noncomputable def c1618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc07f3c0007c3c00c033030f0f3c
noncomputable def c1618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337f0d033430d0034c0df034f0d
noncomputable def c1618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1618tll c1618tlr
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3333cfc33fcf8c333ccfc3ef30803efc08002f008302030833e
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1618t⟩
theorem c1618tll_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tll.values = true := by
  decide +kernel
theorem c1618tlr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tlr.values = true := by
  decide +kernel
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1618tll c1618tlr (by decide +kernel) c1618tll_closed c1618tlr_closed
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 877825557
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0bf023337ccdf00bf3c0307c3c00c0c3c3cf00cd
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfc333ccff333cfbf3e00fbc3e0cf8c33
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 2157761577
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0fe00fb03ec3fb0c13304c3c00c30300307c02
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 3437761577
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c33c0fbc0200f80fe33040c1c304c3c00c3030c004002
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 5997761577
noncomputable def c1622tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0f0f03cfc0f3c03c000c00330300f0303c
noncomputable def c1622tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00800c103304f33cf0cf0333ccccf3f33c
noncomputable def c1622tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c1622tlll c1622tllr
noncomputable def c1622tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc2033083cc2cf308f0c2fc00830c2cc30bf0c2
noncomputable def c1622tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfb333e3ccfbf03e000fb303e3c0f8033e
noncomputable def c1622tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261314) c1622tlrl c1622tlrr
noncomputable def c1622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1622tll c1622tlr
noncomputable def c1622trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccfefc3f80cfe333fb30fe303fbc0fe0c3f8f0fe
noncomputable def c1622trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cc30333c0ccc033cf3f8fcfeff3fbc033
noncomputable def c1622trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c1622trll c1622trlr
noncomputable def c1622trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cfccf30f3cff0f3f03cc30f33c3ccccf3
noncomputable def c1622trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f330f3cc3ff00f0c03f300f3c03c330f
noncomputable def c1622trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c1622trrl c1622trrr
noncomputable def c1622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1622trl c1622trr
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1622t⟩
theorem c1622tlll_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tlll.values = true := by
  decide +kernel
theorem c1622tllr_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tllr.values = true := by
  decide +kernel
theorem c1622tll_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c1622tlll c1622tllr (by decide +kernel) c1622tlll_closed c1622tllr_closed
theorem c1622tlrl_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tlrl.values = true := by
  decide +kernel
theorem c1622tlrr_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tlrr.values = true := by
  decide +kernel
theorem c1622tlr_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261314) c1622tlrl c1622tlrr (by decide +kernel) c1622tlrl_closed c1622tlrr_closed
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1622tll c1622tlr (by decide +kernel) c1622tll_closed c1622tlr_closed
theorem c1622trll_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622trll.values = true := by
  decide +kernel
theorem c1622trlr_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622trlr.values = true := by
  decide +kernel
theorem c1622trl_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c1622trll c1622trlr (by decide +kernel) c1622trll_closed c1622trlr_closed
theorem c1622trrl_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622trrl.values = true := by
  decide +kernel
theorem c1622trrr_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622trrr.values = true := by
  decide +kernel
theorem c1622trr_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c1622trrl c1622trrr (by decide +kernel) c1622trrl_closed c1622trrr_closed
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1622trl c1622trr (by decide +kernel) c1622trl_closed c1622trr_closed
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 2) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 8557761577
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc3e030bc02fc0bcc2fcf3c3c3cf003c00c033030f00c1
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303ccf3f3cfc0f3cccc33f0cccfefcf80fef3fbf33
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 11117761577
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe30cfc0200c0c3c030403e
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 12397761577
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fbcc200fbf02f008f0203080c13cf3f3c30f00300cc003cf0f0c02
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fc0f3c3c00f33cfcf3303cf3330cfc33f3fbf3e03f8cfe00cff33
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 17517761577
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cfc0200c0c3c030403e
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 18797761577
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc3333fbcfef0cfc0200fbc3c00c0c3c03040fe
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 21357761577
noncomputable def c1628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfcf0f0f3c00c033030f3f3c
noncomputable def c1628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf803ef0f833ef3083c20307c02fc0bfc2
noncomputable def c1628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1628tll c1628tlr
noncomputable def c1628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff333ffbffe33fbcfe0ff8c33
noncomputable def c1628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c1628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1628trl c1628trr
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1628t⟩
theorem c1628tll_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tll.values = true := by
  decide +kernel
theorem c1628tlr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tlr.values = true := by
  decide +kernel
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1628tll c1628tlr (by decide +kernel) c1628tll_closed c1628tlr_closed
theorem c1628trl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trl.values = true := by
  decide +kernel
theorem c1628trr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trr.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1628trl c1628trr (by decide +kernel) c1628trl_closed c1628trr_closed
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 23917761577
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fe30cfc0200c0c3c030403e
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 25197761577
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f8cfe3ffbc0200c0c3c030403e
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 8557761597
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30fbf020307c02f30833c3cf0c3c00c0330f0f3f3c
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf303cccf3033fc333ccff3e0cf8f3e30cff33
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 11117761597
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3e0c0bf02f30bf3c0307c3c00c0c3c3cf3c02
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3cc0cff0ccf333cfbf3e30cff33
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 21357761597
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80fe03043c1f008cfc0ff0c3c00c03f003f0ffc
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fcc330ff8ffe0fcc0ff
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 23917761597
noncomputable def c1634tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f02fcf00c1f00bc3c00c033030f0f3c
noncomputable def c1634tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33fbc3e0f0bfc200f833e
noncomputable def c1634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1634tll c1634tlr
noncomputable def c1634trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfc333ffbffe30ccf33
noncomputable def c1634trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c1634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1634trl c1634trr
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1634t⟩
theorem c1634tll_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tll.values = true := by
  decide +kernel
theorem c1634tlr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tlr.values = true := by
  decide +kernel
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1634tll c1634tlr (by decide +kernel) c1634tll_closed c1634tlr_closed
theorem c1634trl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634trl.values = true := by
  decide +kernel
theorem c1634trr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634trr.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1634trl c1634trr (by decide +kernel) c1634trl_closed c1634trr_closed
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 877969237
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e03040300030c0d
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 877969257
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33000bc0200f80c100c000c0004c0d
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 877969277
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33000bc0200f80c100c000c0004c0d
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 877969297
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfc0200f80330034c0d00c000c0304c02
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 877969337
noncomputable def c1639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e03040300030c0d
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1639t⟩
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  decide +kernel
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 877969357
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33000bc0200f80c100c000c0004c0d
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 877969377
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33000bc0200f80c100c000c0004c0d
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 877969397
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfc0200f80330034c0d00c000c0304c02
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 877969457
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c00bc0200f80c100c003c3004c0d
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 877969477
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33300bc0200f800d00c003c0304c0d
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 877969497
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e030403000f0c0d
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 877969557
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e030403000f0c0d
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 877969577
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f0080c200f80c100c003c0c04c0d
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 8557993217
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf00f8c3330340300307c02
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 878049237
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc0200f80c100c000c0330c3d
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 878049277
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e03040300330c3d
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 878049337
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3df3300cc33300c13c33c0c0c3000c00c03303033f0c
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff330cf803ef0fbf02fcf7c02f30bf3e
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 878049357
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33f0080c200f80c100c00cc0c04c3d
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 878049377
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c0bf3df0f4f3d00080010304ccc00c00ccf330c3d
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f0ccf33fcccf3efcfbc3ef30803e0cf8c33
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 878049437
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc0200f8cfd0304c3df0f7cfd
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 878049457
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e030403003f0c3d
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 878049477
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc3ef00803ef0f80c130f4cfc00c00fcf3f3c3d
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 878049577
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0c20f0803e0304c3d00c00fc0c07c02
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 2158057217
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f070c100c30300304cc1
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0fe30cf03ec3f7c0200f80fe
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 2158065217
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0fe00fb03ec3f8cc130f40c100c3030c307c02
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 8558241237
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f8c3303040300033c02
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 8558241257
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00f803330cc002300800100c000c0307c02
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 8558241277
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c03e00ccc330008c0200c000c0307c02
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 8558241297
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03330cc00f300bc0200c000c030403e
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 8558241337
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f8c3303040300033c02
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 8558241357
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00f803330cc002300800100c000c0307c02
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 8558241377
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303c03e00ccc330008c0200c000c0307c02
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 8558241397
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03330cc00f300bc0200c000c030403e
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 8558241457
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff00803e30cc0c100c003c3007002
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 8558241477
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f8c33003cc0200c003c0307c02
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 8558241497
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f8c33030403000f3c02
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 8558241537
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03f8c3303043c100c00f000f3c02
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 8558241557
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f8c33030403000f3c02
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 8558241577
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfbf3e00f8cc2f30bc3efc080c1f008c3c00c003cf0f00c2
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03fcf3303c30ffccc3333cccc3333fbcfef0cccf3
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 8558241597
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf8c3ef0fbcc2f00bf0200fbf3c0cf0f3c30f00300cc003cf0f00c1
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3cc0ff03ff0f33cff3303cfc33fcf8c333ccfcf3
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 9838289217
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f8c3300340300307c02
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 9838369217
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03f8c330f0403d00c00f00307c02
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 14958305217
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc0200f8ccd00c3c300307ccd
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330ffc333cfbf3e30cccf3
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 21358241237
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e30cc0c100c000c0333c02
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 21358241277
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00f8c3303040300333c02
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 21358241297
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc03e03f8c3303043c100c00f00333c02
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 21358241337
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00bf02f3300cc33300c13c33c0c0c3000c00c03303033f0c
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fccf3f3cfc3f3cccc33f0cc33e00fbc3efcfbf33
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 21358241357
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30803c13c00800c2033300301000c00cf00033000c1
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00ccc303f00cfc0cfe0f308003e003f83033
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 21358241377
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ef30803e3c0bc020c0bf020f07ccc03040cc00c00f03330c02
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f00fccf3f3ccc3f3cccc33f0cc0fe3cfbf3e00cff33
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 21358241397
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f833ef30bf02330803e0f07ccc03040cc00c00f03333c02
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ff3ccc3f0cfcf33fccfc3303f8c330ccccf3
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 21358241477
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc3330fbc3ef0cc0c1f008cfc00c00fcf3f003e
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 21358241497
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f00f8c33030403003f3c02
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 21358241537
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cc0fe0ff8c3ff0080c10f040fc00c03f00ff003e
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 21358241557
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc3c100c00fc0307c02
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 21358241577
noncomputable def c1689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f008ffcfff00c133f3cfc00c00f003f03fc
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e0cfbf3e3f0bfc2330bcc20f0803e
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1689tll c1689tlr
noncomputable def c1689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf330cfc330ff8ffefff8333
noncomputable def c1689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3fffccc3ff0fff3f
noncomputable def c1689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1689trl c1689trr
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1689t⟩
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tll.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tlr.values = true := by
  decide +kernel
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689trl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trl.values = true := by
  decide +kernel
theorem c1689trr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trr.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1689trl c1689trr (by decide +kernel) c1689trl_closed c1689trr_closed
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 21358241597
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03f80c10f07c0233f03fc00c03f003f0ffc
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f0ff8ffe30cfc3f
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 22638369217
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cc0fe0ff8c3ff0080fd0ff40c100c03f00f0403e
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 878609257
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cfccdc304ccdf0c8f0cfc3030c00c3c30cc300c1
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 878609277
noncomputable def c1693tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc00330000c33030fc0c30330
noncomputable def c1693tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c33030c30c33300c3ccc3f3300c030030c
noncomputable def c1693tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c1693tlll c1693tllr
noncomputable def c1693tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333040cc1c330400c1ccc30f30cfcc3300c1
noncomputable def c1693tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc337c0cd3c337fcc10f3073cc13f304c0cd
noncomputable def c1693tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249025) c1693tlrl c1693tlrr
noncomputable def c1693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1693tll c1693tlr
noncomputable def c1693trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c8fccdff3343ccdc3334cccdf33373ccd
noncomputable def c1693trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c80cf2c33c8c0f2fc0c800f2c03cbc0f2
noncomputable def c1693trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1693trll c1693trlr
noncomputable def c1693trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8c33ef0cf8033e000f8f03efc0fb033e
noncomputable def c1693trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3cc3cf3cf3cf30f30c0cff0330c3cff0f3
noncomputable def c1693trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c1693trrl c1693trrr
noncomputable def c1693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c1693trl c1693trr
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1693t⟩
theorem c1693tlll_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlll.values = true := by
  decide +kernel
theorem c1693tllr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tllr.values = true := by
  decide +kernel
theorem c1693tll_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c1693tlll c1693tllr (by decide +kernel) c1693tlll_closed c1693tllr_closed
theorem c1693tlrl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlrl.values = true := by
  decide +kernel
theorem c1693tlrr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlrr.values = true := by
  decide +kernel
theorem c1693tlr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249025) c1693tlrl c1693tlrr (by decide +kernel) c1693tlrl_closed c1693tlrr_closed
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1693tll c1693tlr (by decide +kernel) c1693tll_closed c1693tlr_closed
theorem c1693trll_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trll.values = true := by
  decide +kernel
theorem c1693trlr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trlr.values = true := by
  decide +kernel
theorem c1693trl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1693trll c1693trlr (by decide +kernel) c1693trll_closed c1693trlr_closed
theorem c1693trrl_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trrl.values = true := by
  decide +kernel
theorem c1693trrr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trrr.values = true := by
  decide +kernel
theorem c1693trr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c1693trrl c1693trrr (by decide +kernel) c1693trrl_closed c1693trrr_closed
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c1693trl c1693trr (by decide +kernel) c1693trl_closed c1693trr_closed
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 2) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 878609297
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307f0c030730c00c3c300c30f0c
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccc3ef337c3200f8c33
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 878609337
noncomputable def c1695tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c033fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0cffc30f30cfcc303f0c3f033fc0cfc0300c0c0f030330c
noncomputable def c1695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1695tll c1695tlr
noncomputable def c1695trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc323ccc8f3cd3ff34f03200304f0cdff333f3ccfff30fccd
noncomputable def c1695trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc30330f0cc33333ffc8003e3c3c8fcf23cfc80c3e
noncomputable def c1695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1695trl c1695trr
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1695t⟩
theorem c1695tll_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tll.values = true := by
  decide +kernel
theorem c1695tlr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tlr.values = true := by
  decide +kernel
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1695tll c1695tlr (by decide +kernel) c1695tll_closed c1695tlr_closed
theorem c1695trl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trl.values = true := by
  decide +kernel
theorem c1695trr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trr.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1695trl c1695trr (by decide +kernel) c1695trl_closed c1695trr_closed
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 878609357
noncomputable def c1696tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cfc033fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc100037fcccfcf33ffcc0fc33ff0cff030330cfcc33f0cc
noncomputable def c1696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c1696tll c1696tlr
noncomputable def c1696trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc323ccc8f3cd3ff34f0323fc34f0cd03034fc0d3cc34fccd
noncomputable def c1696trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc30330f0cc33333ffc8003e3c3c8fcf23cfc80c3e
noncomputable def c1696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c1696trl c1696trr
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1696t⟩
theorem c1696tll_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tll.values = true := by
  decide +kernel
theorem c1696tlr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tlr.values = true := by
  decide +kernel
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c1696tll c1696tlr (by decide +kernel) c1696tll_closed c1696tlr_closed
theorem c1696trl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trl.values = true := by
  decide +kernel
theorem c1696trr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trr.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c1696trl c1696trr (by decide +kernel) c1696trl_closed c1696trr_closed
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 878609377
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c8f0f23c337f0cd3c0c8f30cfcc33f00c000c3f0300cc3000c1
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff3330c0cff0330cccc3c3e3f0fbf03e000f8f03e030fbfc3e
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 878609457
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0fbccdf304ccdf0cb0c1fcf00c1ccf0030f0c033c3cf0cc1
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 878609477
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3333cbccdf0cbcf20304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 878609497
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3f0fbc3200f8c333337f3c030433c00c3c303cf3ccd
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 878609557
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf334fccdfc3340cc13c3340ccdfccf0333c3ccf00330000c3f03000cf000c1
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cffcf30c3cc3033fc0cff0f33ccfbf03e00cf8003e3c0cbf0323c0fbf33e
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 878617257
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a3673900083b6b0d6aa90edac35011a01db4948d48003b1d9352000ec755268076d250000000c8040ea80768e853aa01da3a00ea807654400000000601a93800018053aa01d95100005b58711
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11a000120d5268000483001c3b6ab880070ed1adaaa9c3b46b6aaa70edaae200080001a388d4800038293520000e0aaa70ed1b5575556d61d240070ed1b557554000e566aa9000068e
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015776433977) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeda00ec3b440018000), (unpackWindows 12 3 5 0x53aa0756aa9554e001ca934046baaa935246a40020000), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015776433977) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 878617277
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aaa80767298554000ec740468076d255554000ec740005b588112352000ec75d550003b1d042a01da7a2aea800050c042a01d9532aa3800018000000000601a938000180aaaa00014300000003201
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x46800048300203b4eb680080edaae2755c000eb6a1550003ada555c000eb6a1570003ada75540000e088d4800038255540000e080005a76841042a01d9ca40020edac3500203b4ed54002000068e
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949166622505) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeda00ec3b4c0018000), (unpackWindows 14 3 5 0x10ad5d5aaaa00421573aae555c02361553aaa555446a40020000), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949166622505) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 878617337
noncomputable def c1704tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cfffc0000cff3c3ff30fc3c3f3f0fccc3fc300ccc3f030000c030300f0c03f30
noncomputable def c1704tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff333f3ccffc303f0c3fc33f0cc3cc33fc0c0cc303c0cfc0300c0c3f033f30c
noncomputable def c1704tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1704tll c1704tlr
noncomputable def c1704trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc32000c8f0323cf340ccd3f334ffcd00334330d0fc3400c100004030103034f0cd
noncomputable def c1704trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc3f330c0cc003e030f83c333cfc80cf23f3c800f23ccc8ff323c3c8fff2
noncomputable def c1704tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1704trl c1704trr
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1704t⟩
theorem c1704tll_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tll.values = true := by
  decide +kernel
theorem c1704tlr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tlr.values = true := by
  decide +kernel
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1704tll c1704tlr (by decide +kernel) c1704tll_closed c1704tlr_closed
theorem c1704trl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704trl.values = true := by
  decide +kernel
theorem c1704trr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704trr.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1704trl c1704trr (by decide +kernel) c1704trl_closed c1704trr_closed
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 878617377
noncomputable def c1705tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x10adb9a54ccbebae6953010aea7654c042b69d95332faea7654ccbeb6e695332fa807654c042a01d95332f3800018000000000601a938000180cbea00014332fada7654c
noncomputable def c1705tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5b9a8112352000ec7410aeb9a9f0042b6e6a7c32faeb9a9f00000000c8072faea769f0042ba9da7c32fada769f0cbea01da7c010a80769f0042b69da7c32fadb9a9f0
noncomputable def c1705tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71650878796) c1705tlll c1705tllr
noncomputable def c1705tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32fceb9ae3d0433ae6b8f72fcdb9ae3dcbf3a9db8f410cea76e3d04336e6b8f410c8076e3dcbf369db8f40020edcd35865e000ec740468076e25cbf201db8f410cda76e3d
noncomputable def c1705tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x865fcd4ed540087353b55865f3b4ed540084ed3b557e5fcd4ed561978ed3b5500203b4ed540006b9a8410001a9da1040005b9a8417e5e3b4ed55f97ced3b55
noncomputable def c1705tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94857281) c1705tlrl c1705tlrr
noncomputable def c1705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2170971765533) c1705tll c1705tlr
noncomputable def c1705trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f97800acd6865e002b359f9780003820021cd735948d4800038200080001a380084edcd657e5fcd73595f97cedcd65865e3b735940080edcd65865f3b73596197f35cd65
noncomputable def c1705trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x21978ed3ada00203b4eb6a1978003ada0021cd2b359f978003ada7e5e3b4eb680084ecacd67e5fcd2b359f97cecacd6865e3b2b3580080ecacd6865f3b2b35a197f34acd6
noncomputable def c1705trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2170987261142) c1705trll c1705trlr
noncomputable def c1705trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f97f35caea865fcd72baa197cedcaea00203b72ba9f97cedcaea00213b72ba80087353ada7e5e3b72ba9f97f353ada865f3b4eb680084ed3ada865fcd4eb6a1978edcaea
noncomputable def c1705trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcbf3ae69eac10ceb9a7ab0433a9d9eaf2fcdb9a7ab04336e69eaf2fcda767ab043369d9eaf2fc80767ab011a000120f2fc80007ab043201d9eaf2fcea767ab
noncomputable def c1705trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2268449514) c1705trrl c1705trrr
noncomputable def c1705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2171054406362) c1705trl c1705trr
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2170987335013) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x735c9db83b735cd5b9ad4ed69d803b73539da63b4c0018000), (unpackWindows 9 3 5 0x219cbf20042197bf2f011a46a40020000), c1705t⟩
theorem c1705tlll_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tlll.values = true := by
  decide +kernel
theorem c1705tllr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tllr.values = true := by
  decide +kernel
theorem c1705tll_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71650878796) c1705tlll c1705tllr (by decide +kernel) c1705tlll_closed c1705tllr_closed
theorem c1705tlrl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tlrl.values = true := by
  decide +kernel
theorem c1705tlrr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tlrr.values = true := by
  decide +kernel
theorem c1705tlr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94857281) c1705tlrl c1705tlrr (by decide +kernel) c1705tlrl_closed c1705tlrr_closed
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2170971765533) c1705tll c1705tlr (by decide +kernel) c1705tll_closed c1705tlr_closed
theorem c1705trll_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trll.values = true := by
  decide +kernel
theorem c1705trlr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trlr.values = true := by
  decide +kernel
theorem c1705trl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2170987261142) c1705trll c1705trlr (by decide +kernel) c1705trll_closed c1705trlr_closed
theorem c1705trrl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trrl.values = true := by
  decide +kernel
theorem c1705trrr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trrr.values = true := by
  decide +kernel
theorem c1705trr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2268449514) c1705trrl c1705trrr (by decide +kernel) c1705trrl_closed c1705trrr_closed
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2171054406362) c1705trl c1705trr (by decide +kernel) c1705trl_closed c1705trr_closed
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2170987335013) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 878617457
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a3673900083b6b0d6ab90edac35011a01db4948d48003b1d9352000ec757268076d250000000c8040ea80768e85baa01da3a00ea80765c400000000601a9380001805baa01d97100005b58711
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11a000120d7268000483001c3b6ab880070ed1adaaadc3b46b6aab70edaae200080001a388d4800038293520000e0aab70ed1b5575576d61d240070ed1b557556000e566ab9000068e
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2015910651705) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xeda00ec3b440018000), (unpackWindows 12 3 5 0x5baa0756ab9556e001cb934046baab935246a40020000), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2015910651705) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 878617477
noncomputable def c1707tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abada769b8042a01da6e2abad9d69b8042b675a6e2aba800058c00000000601a938000180aace0000602aba80769b8
noncomputable def c1707tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc80410ada765cc042a01da7a010ad9d65ccaaea01d973010a80765ccaaeb6759732abada765cc
noncomputable def c1707tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71632906680) c1707tlll c1707tllr
noncomputable def c1707tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abada7672d042a01d9cb6abad9d672d042b6759cb40468076d252352000ec757558003b1d8556000ec76aba807672d
noncomputable def c1707tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8556eb3ad540080eceb555d56eb3ad557558eceb5500083b6b0d400059d6841000169da1061558eceb55
noncomputable def c1707tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71632906029) c1707tlrl c1707tlrr
noncomputable def c1707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95782929) c1707tll c1707tlr
noncomputable def c1707trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x83ad3b5500203b4ed55755bad3b558556eb4ed557558ed3b555d573b3ad56155ceceb5500213b3ad561558ed3b55
noncomputable def c1707trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d563b3ab697558003ada8556000eb69755800038285573b4ed540084ed3b5523520000e08002000068e
noncomputable def c1707trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603581852501) c1707trll c1707trlr
noncomputable def c1707trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21558ed3ada85573b3ab680084eceada5d563b4eb680083aceada00203b3ab69755baceada8556eb3ab69755ceceada
noncomputable def c1707trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a000120c0084ed3ada00203b6ab89755ced3ada5d56eb4eb6a155bad3ada0020eb4eb6a155ced3ada
noncomputable def c1707trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163030746) c1707trrl c1707trrr
noncomputable def c1707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709490394) c1707trl c1707trr
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2209147733) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1db569daceb00769da6eb4c769cece759c3b380018000), (unpackWindows 9 3 5 0x215aaea0040046c2ab5d5646a40020000), c1707t⟩
theorem c1707tlll_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tlll.values = true := by
  decide +kernel
theorem c1707tllr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tllr.values = true := by
  decide +kernel
theorem c1707tll_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71632906680) c1707tlll c1707tllr (by decide +kernel) c1707tlll_closed c1707tllr_closed
theorem c1707tlrl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tlrl.values = true := by
  decide +kernel
theorem c1707tlrr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tlrr.values = true := by
  decide +kernel
theorem c1707tlr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71632906029) c1707tlrl c1707tlrr (by decide +kernel) c1707tlrl_closed c1707tlrr_closed
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95782929) c1707tll c1707tlr (by decide +kernel) c1707tll_closed c1707tlr_closed
theorem c1707trll_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trll.values = true := by
  decide +kernel
theorem c1707trlr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trlr.values = true := by
  decide +kernel
theorem c1707trl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603581852501) c1707trll c1707trlr (by decide +kernel) c1707trll_closed c1707trlr_closed
theorem c1707trrl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trrl.values = true := by
  decide +kernel
theorem c1707trrr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trrr.values = true := by
  decide +kernel
theorem c1707trr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163030746) c1707trrl c1707trrr (by decide +kernel) c1707trrl_closed c1707trrr_closed
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709490394) c1707trl c1707trr (by decide +kernel) c1707trl_closed c1707trr_closed
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2209147733) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
