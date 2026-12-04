import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1620M : Machine 4 := unpackMachine4 3893455277
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103303cc03c43f000c00f033c0ff0
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0ffb3fe333c0fe0fc803ec0fb0fe
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 3893455337
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2c0fb33e03300f100c033033c03cd
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 3893455437
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f103370fc30f00fc03c7cf000f3c3000c0c3033c303c
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2c0f8fcdff343cd3337ccdcf343f2
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 3893455457
noncomputable def c1623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff0ffc303cf3c03f000c303033c33f0
noncomputable def c1623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f130c40f1cff0ffcfff30f1
noncomputable def c1623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1623tll c1623tlr
noncomputable def c1623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbfcd0fcb3f20f373cd3034ccdf334fcd
noncomputable def c1623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcff8ffe03fb0fe0ffbffe
noncomputable def c1623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1623trl c1623trr
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1623t⟩
theorem c1623tll_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tll.values = true := by
  decide +kernel
theorem c1623tlr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tlr.values = true := by
  decide +kernel
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1623tll c1623tlr (by decide +kernel) c1623tll_closed c1623tlr_closed
theorem c1623trl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trl.values = true := by
  decide +kernel
theorem c1623trr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trr.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1623trl c1623trr (by decide +kernel) c1623trl_closed c1623trr_closed
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 3893455477
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03e30f80f100c0cf003f03cd
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 3893455537
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfcff8ccfc0f83cd0fcb0fe03c40fc0ff03f000c0cf03fc03f1
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 3893455557
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfc3f83f2c0fb3fe0fc43fc03c4ff000c0cf003f03cd
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 3893455577
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0f80f100c0cf003f03cd
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 3957463217
noncomputable def c1628tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c40031003c73ff033fc03ff03ffc00ff0ccfc0f3f0cc3c00030300c030f00cfc30ff0
noncomputable def c1628tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff370fcd33f34c3cd00f3703cd03f3400cdcffc4000d33fc730f103fc70ff10ffc700cd
noncomputable def c1628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1628tll c1628tlr
noncomputable def c1628trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ffbc0fe00ff8c03e0ffcb3ff2303fb0ff230fc80ff200fc8c032003cb00f2c0fc8cff2
noncomputable def c1628trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf0ff3f3fcfccf3f30cf0cf3cf3cf0c03fcffecc00f0ffef0ff80ffe33ff830cf
noncomputable def c1628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c1628trl c1628trr
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1628t⟩
theorem c1628tll_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tll.values = true := by
  decide +kernel
theorem c1628tlr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tlr.values = true := by
  decide +kernel
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1628tll c1628tlr (by decide +kernel) c1628tll_closed c1628tlr_closed
theorem c1628trl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trl.values = true := by
  decide +kernel
theorem c1628trr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trr.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c1628trl c1628trr (by decide +kernel) c1628trl_closed c1628trr_closed
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 4021463217
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f340cdc3373cdc3c703103c7cf000c0cf000c400d
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303f03e300fc0f3fc83f2cfc8cf203cb0f2f3cbff2
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 4085463217
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd03370cd0f340f1c3c7cf000c0cf000c400d
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0f8c03303f3f23fcb0f2c0c80f20fcbff2
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 4149463217
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff343cd03370cdcf340f1c3c7cf000c0cf000c400d
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc03000f003303cff2ffc83f203cb0f2cfcb03e
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 4341463217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f370cdc0340cd0f340f1c3c7cf000c0cf000c400d
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0f8c03303f3f23fcb0f2c0c80f20fcbff2
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 4405463217
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c30cf300f800f200fcb300300f34000d003340031000c030f0003c4c032
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 4469463217
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff34032cf370cd0f34fcd00340f1c3c7cf000c0cf000c40cd
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00f300c00f303cff2ffc83f203cb0f2cfcb03e
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 4597463217
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3343cdc33700d0334ccdc3c403103c4cf000c3c30f3c000d
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30cfff2c0f8c0fcfcb0f20fcb0323f37fcd03c8ff2
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 4725463217
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff343cd03370cdcf340f1c3c7cf000c0cf000c400d
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc33c0f8c33303f3f23fcb0f2f0c80f20fcbff2
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 4789463217
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff343cd03370cdcf340f1c3c7cf000c0cf000c400d
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33303cff2ffc83f203cb0f2cfcb03e
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 4981463217
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf34fcd03370cd0f340f1c3c7cf000c0cf000c400d
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0f8c33303f3f23fcb0f2c0c80f20fcbff2
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 5045463217
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34000d003340031000c030f00cfc000f1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33f30330c03cc03e300c800f200fc8c0fe
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 5109463217
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03200f340fcd0003433f103fc400cd000c40ff00ffc030f0000c0c0f00cfc000f1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf3033f30330c03c30cf03ff8c0fe30ffb003e00fc80ff2300f8cffe
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 3893471217
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfcff8ccfc3fb03e03f83fe0f340f10fc43f000c0cf03fc03f2
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 3893479217
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10f343f000c00f033c0ff0
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c3fec0f80fec3fb3fe
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 3893495217
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f0fec0fb33ecff80f10f34cf000c03303fc03f2
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 3893503217
noncomputable def c1644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc033f0ccfc03ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c1644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf230f340fcd33f340ff10fcc73f31003c403cd
noncomputable def c1644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1644tll c1644tlr
noncomputable def c1644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fe303f80cfe333f8c03e30fc80ff233fc8cf3e
noncomputable def c1644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c3ccf0fc3c30cfcc33f3ccf
noncomputable def c1644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1644trl c1644trr
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1644t⟩
theorem c1644tll_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tll.values = true := by
  decide +kernel
theorem c1644tlr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tlr.values = true := by
  decide +kernel
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1644tll c1644tlr (by decide +kernel) c1644tll_closed c1644tlr_closed
theorem c1644trl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644trl.values = true := by
  decide +kernel
theorem c1644trr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644trr.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1644trl c1644trr (by decide +kernel) c1644trl_closed c1644trr_closed
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 4021511217
noncomputable def c1645tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cd003c7c00d30334c031000c030f0cc3c3c031
noncomputable def c1645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccb33323cccbf032f0f37c0323c0c83332
noncomputable def c1645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1645tll c1645tlr
noncomputable def c1645trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fbf0f200fcb30f23fccbff320c3c8f0f2
noncomputable def c1645trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cf00ffc03c33c3fc00cf0c3fc30ff3c3
noncomputable def c1645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1645trl c1645trr
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1645t⟩
theorem c1645tll_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tll.values = true := by
  decide +kernel
theorem c1645tlr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tlr.values = true := by
  decide +kernel
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1645tll c1645tlr (by decide +kernel) c1645tll_closed c1645tlr_closed
theorem c1645trl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trl.values = true := by
  decide +kernel
theorem c1645trr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trr.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1645trl c1645trr (by decide +kernel) c1645trl_closed c1645trr_closed
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 4085511217
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330f0fecff8fc30fc83cd0cc8ff000c0cf003c703e
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 4149511217
noncomputable def c1647tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc00ff033fc0c3f0000c0c0f00c3c033f0
noncomputable def c1647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc80f3200fc803cd0cfc40ff10ffc40fcd
noncomputable def c1647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1647tll c1647tlr
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c33cf33f3c30cf0ff0cc0cf30f3ccffe03ffb0ffec0ff8c03ec03f8c0fe30ff833c3
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1647t⟩
theorem c1647tll_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tll.values = true := by
  decide +kernel
theorem c1647tlr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tlr.values = true := by
  decide +kernel
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1647tll c1647tlr (by decide +kernel) c1647tll_closed c1647tlr_closed
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 4341511217
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83cd00c833203c400d00c0cf03fc030d
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf330cfc3333cc03ccfb0fecff8f03
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 4405511217
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc43cd0cc8ff000c00f033c00f1
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333f3fe0cfb33ec3f8cc3
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 4469511217
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cc03e0cf0c0f0f00f340f32000c030f0003c403f2
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 4789511217
noncomputable def c1651tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc033f03cfc03ff0033c03cf0000c030f03c3c0fcf0
noncomputable def c1651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f803f203fc8c03e03f343fcd00fc403cd0cf340f32
noncomputable def c1651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1651tll c1651tlr
noncomputable def c1651trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff8c3fef0ff8cffef03f8ccfe33cfbcf3e303fbccfe
noncomputable def c1651trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0cf3cf3cf0ff3c3ccf0ffcc30cf3c33cfccf
noncomputable def c1651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1651trl c1651trr
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1651t⟩
theorem c1651tll_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tll.values = true := by
  decide +kernel
theorem c1651tlr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tlr.values = true := by
  decide +kernel
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1651tll c1651tlr (by decide +kernel) c1651tll_closed c1651tlr_closed
theorem c1651trl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651trl.values = true := by
  decide +kernel
theorem c1651trr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651trr.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1651trl c1651trr (by decide +kernel) c1651trl_closed c1651trr_closed
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 4981511217
noncomputable def c1652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cf0fecff8ff30fc83cd0cc8ff000c0cf003c703e
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  decide +kernel
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 5045511217
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83f10f34ff000c0cf00fc00f1
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333f3fec0fb0fe0ff8cf3
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 5109511217
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc43cd0cc8ff000c0cf00fc00f1
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3f3fe03fb0fe0ff8cf3
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 3957519217
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c0cccfc3f83f2c0fb3fe0fc4ff003c4cf000c00f00fc03cd
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 4021519217
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fec0fb0fe0c0c3f10f34ff000c0cf003c43f2
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 4085519217
noncomputable def c1657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340f1c3c4ff000c0cf0f3c3ff0
noncomputable def c1657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc80f23f37fcdc0cb0f2
noncomputable def c1657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1657tll c1657tlr
noncomputable def c1657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0cc03c0fb0fecff8303
noncomputable def c1657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f0c3f30f3c3cccf
noncomputable def c1657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1657trl c1657trr
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1657t⟩
theorem c1657tll_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tll.values = true := by
  decide +kernel
theorem c1657tlr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tlr.values = true := by
  decide +kernel
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1657tll c1657tlr (by decide +kernel) c1657tll_closed c1657tlr_closed
theorem c1657trl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657trl.values = true := by
  decide +kernel
theorem c1657trr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657trr.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1657trl c1657trr (by decide +kernel) c1657trl_closed c1657trr_closed
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 4149519217
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3e00fc80ff200f3403f103fc40fcd0ffc033f003fc030f0000c000f000fc000f1
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf0cf3c0fcf0c33c0fc30033c03cf03c0c0ffe33ff803fe003f8c0fe30ff803c3
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 4277519217
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3feccfb0fe0c0c3cd0fc8ff000c0cf003c703e
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 4341519217
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc800f2300c8cf0d00f34cc323003400f1000340031000c030f0030c4cc0d
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f0c33f33c303c0f3f030c03f30030f00c0003300f8cc3e0c00f3c03
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 4405519217
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc43cd00c8ff000c00f033c00f1
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c0cf03333f3fec0fb33ec3f8c03
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 4469519217
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf000f0fecff8303c0f83cd0fc8ff000c0cf003c733e
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 4597519217
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0ccc3cd0fc8ff000c0cf003c703e
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 4661519217
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf10fc4ff000c0cf00fc00f1
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c333333c3fe0fcb03ec3fb3fe
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 4725519217
noncomputable def c1665tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370f10f373cd3fc3ff000c0cf0f3c00f1
noncomputable def c1665tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c83f2cfcb0f2c0cbc3203c8cf2
noncomputable def c1665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1665tll c1665tlr
noncomputable def c1665trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc33c0fb0fecffbc33
noncomputable def c1665trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ff03c30fcc3ff0f
noncomputable def c1665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1665trl c1665trr
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1665t⟩
theorem c1665tll_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tll.values = true := by
  decide +kernel
theorem c1665tlr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tlr.values = true := by
  decide +kernel
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1665tll c1665tlr (by decide +kernel) c1665tll_closed c1665tlr_closed
theorem c1665trl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665trl.values = true := by
  decide +kernel
theorem c1665trr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665trr.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1665trl c1665trr (by decide +kernel) c1665trl_closed c1665trr_closed
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 4789519217
noncomputable def c1666tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370f10f373cd3fc3ff000c0cf0f3c00f1
noncomputable def c1666tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe3fcbff2c0f83f2c0c80f2c3cb3f2
noncomputable def c1666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1666tll c1666tlr
noncomputable def c1666trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3ccccf3330cfc330ccff33
noncomputable def c1666trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ff03c30fcc3ff0f
noncomputable def c1666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1666trl c1666trr
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1666t⟩
theorem c1666tll_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tll.values = true := by
  decide +kernel
theorem c1666tlr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tlr.values = true := by
  decide +kernel
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1666tll c1666tlr (by decide +kernel) c1666tll_closed c1666tlr_closed
theorem c1666trl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666trl.values = true := by
  decide +kernel
theorem c1666trr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666trr.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1666trl c1666trr (by decide +kernel) c1666trl_closed c1666trr_closed
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 4917519217
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cccccfc3fb03eccfb3fe0f340f10fc4cf000c00f03fc03f2
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 4981519217
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3feccfb0fe0ccc3cd0fc8ff000c0cf003c703e
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 5045519217
noncomputable def c1669tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc033f0ccfc03ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c1669tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2033c803f230fc80fcd03fc403cd30f34cfcd
noncomputable def c1669tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1669tll c1669tlr
noncomputable def c1669trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3330ff8cffe03ccc0cfe300f8cf3e303f8ccfe
noncomputable def c1669trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c3ccf0fc3c30cfcc33f3ccf
noncomputable def c1669tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c1669trl c1669trr
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1669t⟩
theorem c1669tll_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tll.values = true := by
  decide +kernel
theorem c1669tlr_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tlr.values = true := by
  decide +kernel
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1669tll c1669tlr (by decide +kernel) c1669tll_closed c1669tlr_closed
theorem c1669trl_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669trl.values = true := by
  decide +kernel
theorem c1669trr_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669trr.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c1669trl c1669trr (by decide +kernel) c1669trl_closed c1669trr_closed
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 5109519217
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0ccf0fecff80f3c0f83cd0fc8ff000c0cf003c733e
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 3893535237
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf3300f1c3c700c00c0cf0f3c0ccc
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcb03e333f3f23ff7ffd0fc8ff2
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 3893535277
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0f80f100c0cf033303fd
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 3893535337
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2c0fb33e33300f100c0cf00c303fd
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 3893535357
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff43f2c0f80f100c0cf0333033d
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 3893535377
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4fcc03c4ff000c00f033c0ccc
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f3fe333f33e0fcb03e0cfb0fe
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 3893535437
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c3f2c0f8ffdf3f43fdfff40f133f3cfcf3c0030f0c0cf0f0f0cfd
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 3893535457
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffcf3c3c3c00c3c3033c0cfc
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe333c3f2c0f8cfe0ff4ffdf0f4cfdf3f7ffd
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 3893535477
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03ef0f80f100c0cf033f03fd
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 3893535537
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3f3fe333f03e0ff43f2c3f80f10ff0ffc3fc003033c03f033f03f1
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 3893535557
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2c0f80f100c0cf033f03fd
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 3893535577
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3f3fe333f0fe0fcb03e0ff83f13ff00f13fc003033c03f033f03fd
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 3893535597
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3ff00f10fc4ff000c0cf00fc0cfc
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c3fec0f80fec3fb3fe
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 3893543237
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c7c3df0c4fccff300f10f300ccc333cf000c0cf000333cc
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33fbff2c0fbcfecfcbffd0fcb3fdf3f43fd3ff4ff2
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 3893543257
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd30f40f1c3c7c3dff333cc3f33cf000c0cf00f33c31
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf33fbff2c0fbcfecfcbffd0fcb3fdf3f43fd3ff4ff2
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 3893543277
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd03c7fccf0c43f10f30ff0ffc3cf000c0cf00fc0fcc
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3fe33fbcfecffb03e03fbffd0ff4ffd0fcb0fe
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 3893543297
noncomputable def c1686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf30fcc3fc3ff00f33cf00fc30f000c00f033c33f0
noncomputable def c1686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7ff1f0f4cfd0fc73f1f0c40f1c3c4ff1
noncomputable def c1686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1686tll c1686tlr
noncomputable def c1686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfec0f80fec3f8ff2ffc83f23ff7ffdcfc803e
noncomputable def c1686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfcff8ffefff8ccf
noncomputable def c1686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1686trl c1686trr
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1686t⟩
theorem c1686tll_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tll.values = true := by
  decide +kernel
theorem c1686tlr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tlr.values = true := by
  decide +kernel
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1686tll c1686tlr (by decide +kernel) c1686tll_closed c1686tlr_closed
theorem c1686trl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686trl.values = true := by
  decide +kernel
theorem c1686trr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686trr.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1686trl c1686trr (by decide +kernel) c1686trl_closed c1686trr_closed
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 3893543337
noncomputable def c1687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cffc000c3033cf000c033033c0ff0
noncomputable def c1687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4fcc3c33f0c0f33fcc
noncomputable def c1687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1687tll c1687tlr
noncomputable def c1687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffd0fcbcfdf0f7f3d33f43fd
noncomputable def c1687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333f3fec3f8cfef3f8ffe
noncomputable def c1687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1687trl c1687trr
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1687t⟩
theorem c1687tll_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tll.values = true := by
  decide +kernel
theorem c1687tlr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tlr.values = true := by
  decide +kernel
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1687tll c1687tlr (by decide +kernel) c1687tll_closed c1687tlr_closed
theorem c1687trl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687trl.values = true := by
  decide +kernel
theorem c1687trr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687trr.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1687trl c1687trr (by decide +kernel) c1687trl_closed c1687trr_closed
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 3893543357
noncomputable def c1688tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cffc033f0ccfc00ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c1688tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c73fcc3ff33ffcc03f30cfccccf30f3ccfcf303fcc
noncomputable def c1688tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1688tlll c1688tllr
noncomputable def c1688tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff13ffc7f3f103fc43ff10cfc733f10fcc73f31003c4f3f1
noncomputable def c1688tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f4ff3dffcf430fd33cf43f3d3c0f7f03d03cf73f3d
noncomputable def c1688tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1688tlrl c1688tlrr
noncomputable def c1688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1688tll c1688tlr
noncomputable def c1688trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff4c3fd0cff733fd3f3f7fcfdfc3f43cfdcf3f403fd
noncomputable def c1688trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc803f230fc80ff23fff7fffd33ff43ffdcfff40cf2
noncomputable def c1688trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1688trll c1688trlr
noncomputable def c1688trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffecfff8c3fe03ff8cffefc3f80cfe33cf8c0fe3c3f8ccfe
noncomputable def c1688trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c33cfccf3c3fcfcc33c3ccfffff83f0f0c33f3ccf
noncomputable def c1688trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c1688trrl c1688trrr
noncomputable def c1688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1688trl c1688trr
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcfcc3300), c1688t⟩
theorem c1688tlll_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlll.values = true := by
  decide +kernel
theorem c1688tllr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tllr.values = true := by
  decide +kernel
theorem c1688tll_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1688tlll c1688tllr (by decide +kernel) c1688tlll_closed c1688tllr_closed
theorem c1688tlrl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlrl.values = true := by
  decide +kernel
theorem c1688tlrr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlrr.values = true := by
  decide +kernel
theorem c1688tlr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1688tlrl c1688tlrr (by decide +kernel) c1688tlrl_closed c1688tlrr_closed
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1688tll c1688tlr (by decide +kernel) c1688tll_closed c1688tlr_closed
theorem c1688trll_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trll.values = true := by
  decide +kernel
theorem c1688trlr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trlr.values = true := by
  decide +kernel
theorem c1688trl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1688trll c1688trlr (by decide +kernel) c1688trll_closed c1688trlr_closed
theorem c1688trrl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trrl.values = true := by
  decide +kernel
theorem c1688trrr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trrr.values = true := by
  decide +kernel
theorem c1688trr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c1688trrl c1688trrr (by decide +kernel) c1688trrl_closed c1688trrr_closed
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1688trl c1688trr (by decide +kernel) c1688trl_closed c1688trr_closed
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 3893543397
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f0c33cc03e00ff403f23c3f800f13c0f433cc000c030f0fc0c430fd
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 2) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 3893543437
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffcf3c3c3c00c3c3033c0cfc
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe333c3f2c0f8cfe0ff4ffdf0f4cfdf3f7ffd
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 3893543457
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfff3c3103c43fc00c0cf0f3c0ffc
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0f8cfef3fbffdf3f43fd3ff43f2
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
noncomputable def c1692M : Machine 4 := unpackMachine4 3893543477
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfff3c3103c43fc00c0cf0f3c0ffc
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0f8cfef3fbffdf3f43fd3ff43f2
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 3893543497
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3d0ff0ffc00c0cf0f3c3ffc
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33fbcfe333c3f20ff4ffdfff703e
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 3893543537
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1f0f7c313ff3ffc03c4ff0ffc3cf000c0cf00fc03fc
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf33fbcfecff83f2c0f8ffdf3f43fdfff70fe
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 3893543557
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3dfff3c3103c7ff00ff3cf000c0cf03fc0ffc
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf33fbcfecff83f2c0f8ffdf3f43fdfff70fe
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 3893543577
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd03c7ffcf0c43f10ff0ff0ffc3cf000c0cf00fc0ffc
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3ff83fecffbffe33fb03ec3fbffd0ff4ffd0fcbcfe
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 3893543597
noncomputable def c1697tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fcfc0c7fff00cff0f3fc03fc03ff0000c030f00cfc0fff0
noncomputable def c1697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff403fd0cff4f3fd0c3f4f0fd03fc4f03dfc0f7f0fd
noncomputable def c1697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1697tll c1697tlr
noncomputable def c1697trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff8c0fe3c3fbf0fe00fc80ff20fff4fffdffff4c03e
noncomputable def c1697trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcff3ff830cff0ff80ffe33ff833cf
noncomputable def c1697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c1697trl c1697trr
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1697t⟩
theorem c1697tll_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tll.values = true := by
  decide +kernel
theorem c1697tlr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tlr.values = true := by
  decide +kernel
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1697tll c1697tlr (by decide +kernel) c1697tll_closed c1697tlr_closed
theorem c1697trl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trl.values = true := by
  decide +kernel
theorem c1697trr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trr.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c1697trl c1697trr (by decide +kernel) c1697trl_closed c1697trr_closed
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 3893551237
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe333c3fd0fcb03e03303cc00c0cf000300f1
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 3893551277
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f10ff4ff000c0cf00fc03cc
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333c3fe03fb0fe33fb3fe
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 3893551297
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f200f80f10fc43fd0fc0ff000c00f033c03cc
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cf0ffb3fe03fb0fe33f8ffe
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 3893551337
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cffe333ccfeccfb0fecff83f203c43fd3fc00300cc0cf00f3303e
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 3893551357
noncomputable def c1702tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cc03f333ff0ccfc03ff000f333cf000fc330f0000c030f00f3c033f0
noncomputable def c1702tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc8c3f203ff4cffd033c80ff100ff73f3103cc43f31003c4c3fd
noncomputable def c1702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1702tll c1702tlr
noncomputable def c1702trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff833fe333f83cfecf3f830fecc3f8cf3e33fc8c03e303f80cfe
noncomputable def c1702trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcf33c33cfccf3c30cfcc33f3ffe33ff83ffe0fc3c3ccf
noncomputable def c1702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c1702trl c1702trr
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1702t⟩
theorem c1702tll_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tll.values = true := by
  decide +kernel
theorem c1702tlr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tlr.values = true := by
  decide +kernel
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1702tll c1702tlr (by decide +kernel) c1702tll_closed c1702tlr_closed
theorem c1702trl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702trl.values = true := by
  decide +kernel
theorem c1702trr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702trr.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c1702trl c1702trr (by decide +kernel) c1702trl_closed c1702trr_closed
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 3893551437
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf3c3c3c00c3c3033c0cfc
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3e33fbcfefff43f2f3f43fd3ff703e
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 3893551477
noncomputable def c1704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03e33f80f100c0cf00ff03fd
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1704t⟩
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  decide +kernel
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 3893551497
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcb03e33f80f100c0cf00ff03fd
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 3893551537
noncomputable def c1706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cffe333ccfec0fb0fecff83fd03c43f13fc003033c03f00ff03f2
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1706t⟩
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  decide +kernel
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 3893551557
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3ff8ccf33fb03ec3fb3fe0ff40f10fc4ff000c0cf00ff03f2
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 3893551577
noncomputable def c1708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcffb0fe33f8ffe0fc80f10ff4ff000c0cf00ff303e
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1708t⟩
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  decide +kernel
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 3893559217
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fcb03e03c403033c03fd
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 3893575217
noncomputable def c1710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f0fe0fcb03ecff80f10fc43f000c0cf03fc03fd
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1710t⟩
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  decide +kernel
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 3893583217
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc0fb0fecff83f10ff4ff000c0cf003c43f2
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 3893591217
noncomputable def c1712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f03ec3fb3fe03c43fd00c0cf03fc03f2
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1712t⟩
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  decide +kernel
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 4021599217
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fec0fb0fe0f0c0fd0ff4ff000c0cf003c43f2
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 4085599217
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333c3fe03fb0fecff83f20fc43fd3fc003033c03f003c703e
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 4149599217
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83f10ff43f20fc0ff000c00f033c00f1
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3f3fe03fb0fe0ff83c3
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 4277599217
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcffb33ec3f83c30fc80f10ff4cf000c03303fc303e
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 4341599217
noncomputable def c1717tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1300f403310ffc33ff003cc73cf00cfc330f0000c030f00f3c333f0
noncomputable def c1717tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f230fc80cf2300c8c0f2333c8c3fd03ff4cf3d30cf40f3d00ff4cffd
noncomputable def c1717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1717tll c1717tlr
noncomputable def c1717trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30f30c3cc00c30c30330cccfe30ff8cf3e300f8c33e303f8cffe
noncomputable def c1717trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333cfcff3c3ccf0c33f30cfcf33f330f0fc3f300f0ff0f3fc30cc3f3f0f
noncomputable def c1717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c1717trl c1717trr
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1717t⟩
theorem c1717tll_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tll.values = true := by
  decide +kernel
theorem c1717tlr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tlr.values = true := by
  decide +kernel
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1717tll c1717tlr (by decide +kernel) c1717tll_closed c1717tlr_closed
theorem c1717trl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717trl.values = true := by
  decide +kernel
theorem c1717trr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717trr.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c1717trl c1717trr (by decide +kernel) c1717trl_closed c1717trr_closed
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 4405599217
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc43fd0cc8ff000c00f033c00f1
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f0cfc3333f3fe0cfb33ec3f8cc3
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 4469599217
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf000f0fecff8303c0f83fd0fc8ff000c0cf003c733e
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 4661599217
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4cfd0ff4ff000c0cf00fc00f1
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccccf0f3c3fec0f80fec3fb3fe
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 4789599217
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0fc8ff000c0cf003c703e
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 4917599217
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfcffb03ec3f83f30ff40f10fc43f000c0cf03fc03f2
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 4981599217
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fec0fb0fe0fcc3f10ff4ff000c0cf003c43f2
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 5045599217
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0fc8ff000c0cf003c703e
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 5109599217
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3fb3fe0fcc3fd0fc8ff000c0cf003c703e
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 3896647217
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfc3f83fecff8ff10fc8cf100c00f10fc703e
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 3963847217
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fc8cf1f3c40f100c3030c3c7032
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cffefff83fec0fb0fecff8c03
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 4027847217
noncomputable def c1728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333f03e3fcbff2300c3f233cbcf2c3c4030c0c40f1c0cb3f2
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1728t⟩
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  decide +kernel
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 4283847297
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2f3cb03233c83f233c40f1c3c400c00c3030c033cf1
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf300fc0ff33cffefff83fec0fb0fecff8003
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 4283847357
noncomputable def c1730tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c31f0c403100c000cc033031
noncomputable def c1730tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cf2c0c80f2c3cbcf2
noncomputable def c1730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1730tll c1730tlr
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f300cc0f333cffe0ffb3fe33fb03e03fb0fef3fbffe
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1730t⟩
theorem c1730tll_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tll.values = true := by
  decide +kernel
theorem c1730tlr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tlr.values = true := by
  decide +kernel
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1730tll c1730tlr (by decide +kernel) c1730tll_closed c1730tlr_closed
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 4283847397
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c80032f00c8300c000c0000cf003000f1
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c000f3c03f3003300f800030c00cf003
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 4283847557
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf2c0c8cf20fcb0f133c703c00c003c03c7cf1
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cffefff83fec0fb0fecff8c03
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 4283847597
noncomputable def c1733tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1033c7c33c0ccf3333cf00f0033c000c00330300f0c33c
noncomputable def c1733tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c8ccf2f33c83cf20c3cb30f2f00c8c0f2f03c80cf2
noncomputable def c1733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1733tll c1733tlr
noncomputable def c1733trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc3cf30f30c33c30c0cc330cfb3003300f8033ec0cf830c3
noncomputable def c1733trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c0ccf3333fcccfccc3cf30fcc03cf00f0cc3c30cf
noncomputable def c1733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64707) c1733trl c1733trr
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1733t⟩
theorem c1733tll_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tll.values = true := by
  decide +kernel
theorem c1733tlr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tlr.values = true := by
  decide +kernel
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1733tll c1733tlr (by decide +kernel) c1733tll_closed c1733tlr_closed
theorem c1733trl_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trl.values = true := by
  decide +kernel
theorem c1733trr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733trr.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64707) c1733trl c1733trr (by decide +kernel) c1733trl_closed c1733trr_closed
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 2) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 4603863217
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c8ccdf33703203c70f100c3c3000c700d
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f3fcbff2f3c83f2cfcb03e
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 4603871217
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f33703233cb0f100c3c3003c4ccd
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333f03ecfc8ff2ffc8c33
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 4603879217
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8032c0c8cf2c3c4ccd00c3c3003c7ccd
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03fc0f333f03ecfc8ff2ffc8c33
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 4603911217
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cb3cf2cc3cbc0f20c3c80cf2f00cb30cd300c800f1000c0f0300c334c0f2
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30f0c33c330fcc03cf00f3cc3cc33ef0cf8c03eff3c803f200cfb3033
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 2) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 4603919217
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233c8ccdf3340f100c3c30c3c7032
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfcc3cf0ffc3cc0ff03f03e3fcbff230cc30f
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 4603943217
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2f3cb03233c83f233f70f1f0f7c3100c3c3003c7cfd
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc33f03fccf3ff83fecff8cfec0fb0fef3fbffe
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 4603951217
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcb03ecfcbcf20fc8ff2c0c8cfdf3f40f100c3c30c3c4cf2
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf30cfc0ff33f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 4603959217
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f3f703233cb0f100c3c3003c4cfd
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333f03ecfc8ff2ffc8c33
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 4603983217
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cbffdc0cb3fdf3f43fd3ff7ff1cfc4ff1c3c4030f0c00f10fc4cfd
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ffff8c33333f3fec3f83feffc83f2cfc8ff2c0f8ffe
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 4603991217
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fc8cfdf3f40f100c3c30c3c7032
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cffefff83fec0fb0fecff8c33
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 4603999217
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fc8cfdf3f40f100c3c30c3c7032
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf30cfc0fc0f80fec3f8ccf
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 4667847217
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcb03e0fcb3f23fcb03233c80f100c3c31c3c7cf2
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cffefff83fe33fbcfecff8c33
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 4923847357
noncomputable def c1746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f310f333cc00c00ccc330331
noncomputable def c1746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2c3c8cf2c0cb33203cbcf2
noncomputable def c1746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1746tll c1746tlr
noncomputable def c1746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe3ffbffe33fbcfeccf80fec3f83fe
noncomputable def c1746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f33ccff3303ff0f
noncomputable def c1746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1746trl c1746trr
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1746t⟩
theorem c1746tll_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tll.values = true := by
  decide +kernel
theorem c1746tlr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tlr.values = true := by
  decide +kernel
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1746tll c1746tlr (by decide +kernel) c1746tll_closed c1746tlr_closed
theorem c1746trl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746trl.values = true := by
  decide +kernel
theorem c1746trr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746trr.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1746trl c1746trr (by decide +kernel) c1746trl_closed c1746trr_closed
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
