import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c1615M : Machine 4 := unpackMachine4 726188897
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f10c3330c03c700c00c0c300030c0c
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc033c0ccc0e03f70fdf0c8cce
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 1238188897
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce03ccc3d00c030c03c7c32
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 86188997
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce000fff2fccbcf23338c3d3cf430c00c033003c7c32
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 214188997
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccce3f383f203cbcf2ffc833200cbc3230f40300c300f13cf7f32
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 406188997
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f38003f3cbff23338f3df0c80f100c030c30f7f32
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 534188997
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33338fce0fc80f2f3cbff2f0c8f3d00c80f100c030c30f7f32
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 598188997
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f38003f3cbff23338f3df0c80f100c030c30f7f32
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 726188997
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4c3d3cf400c00c0c303cc030c
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccce3f38c0efccbcf2ffc8f0e
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 854188997
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccce3f3bff2fccbcf2033bc323cf4c3203c40300cc030c30f4f32
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 1110188997
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f38033f3cbff23338f3df0c80f100c030c30f7f32
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 1174188997
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f38033ffcbcf20fc8ccefcc8f3df0c80f100c030c30f40f2
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 1238188997
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33f3bff23338033fcc8f3df0c80f100c030c30f7cf2
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 86189097
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cf3f3c03c433c00c3030c0f333c
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f338c03330fc32f3c4c3df0f4cce
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 726189097
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf3f3c03c7c3c00c3c3030f033c
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccccef3f7c32f03bcce
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 86189197
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce030fff2fccbcf23338c3d3cf433c00c003c03c7c32
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 150189197
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c833d3cf4c3203c403d00c03300cf0c3d
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccce0f38fce3fcbff2fcc8cf2f3c80ce
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 214189197
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380c30c3bff20038ccefcc8f3df0c80f100c033c30f7cf2
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 406189197
noncomputable def c1632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce030fff2fccbcf23338c3d3cf433c00c033003c7c32
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1632t⟩
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  decide +kernel
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 534189197
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33338fce0fc80f2f3cbff20cc8f3df0c80f100c033c30f7f32
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 598189197
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c33f3bff23338003fcc8f3df0c80f100c033c30f7cf2
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 790189197
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380f3f3cbff23338f3df0c80f100c033c30f7f32
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 854189197
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33338fce303bcf2ffc8f0ef0c8c3d3cf433c00c003c03c7f32
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 1174189197
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03cfff2f3c83f23338f3df0c80f100c033c30f7f32
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 1238189197
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccccef3cbff23f38f3df0c80f100c033c30f7f32
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 1311788817
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7cf10fc4ff1c3c00f100c303003c0cf1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff038cce33f7cfdf0cbcce
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 2591788817
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x333830f30f403003c7c32
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 3871788817
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f2333bc3200c00f130f40f2
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 5535788817
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c30f3f3bff233380c3fcc8f3df0c80f100c033030f7cf2
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 6175788817
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cbc0e33f43fd3ff40f10fc43f000c0cf03fc0c3d
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3c3f3cfccc0fc0cc0f3f338fceff3b0f3
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 7711788817
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0c3fcf2ffc8cce3cf7c3200c00f130f7f32
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 8991788817
noncomputable def c1645tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b80079b92de6000227400280eebb1000aecbaec400065cc28100000000600000000328100007730a04002800048d
noncomputable def c1645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbce20000e08b79d6ae8e501520000e08b7980ee8e5016f57666e40029dcc5dd000b5731774b799eae8e5
noncomputable def c1645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24593144249) c1645tll c1645tlr
noncomputable def c1645trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f38d6b5ababce2001eaeaf3880f5ababce27ad6ae80559eaecb2000a7765cb8002d5d972e015603bb2c8055d6aecb2
noncomputable def c1645trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f5ab993c05b80ee64f016e7ab993c00000ee6172de603d5d18b799eb57462de75ad5d180003b2e617
noncomputable def c1645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788529182534) c1645trl c1645trr
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671119142) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15764eecd6b53d6a03d5d9756ae3d5c03b80038000), (unpackWindows 4 3 5 0x16e5bcc0028000), c1645t⟩
theorem c1645tll_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tll.values = true := by
  decide +kernel
theorem c1645tlr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tlr.values = true := by
  decide +kernel
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24593144249) c1645tll c1645tlr (by decide +kernel) c1645tll_closed c1645tlr_closed
theorem c1645trl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trl.values = true := by
  decide +kernel
theorem c1645trr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645trr.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788529182534) c1645trl c1645trr (by decide +kernel) c1645trl_closed c1645trr_closed
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671119142) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 10271788817
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3830fffcbcf20fc8ccefcc8032f0c8c3d00c00f13cf40f2
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 11935788817
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30fffc8cce3f3bc32fcc8c3d00c00f13cf7cf2
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 12575788817
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8cfd3ff7c320fc4c3d00c00f003c4f3d
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3c033003cc0ff338fcef03bf0e333bfce
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 14111788817
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc323338c3d00c0cf003c43fd
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 15391788817
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f333bcce0cfcc3df0f4cf100c00f1f3c7c32
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 17055788817
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f383033338ff2ffc83ce33cbc32fcc8c3d00c00f13cf7cf2
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 17695788817
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf23ff7c32fcc8c3d3cf40f100c00f00fc4cfd
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fff3833330ffcce0f3bf0effcbc0e3338fce
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 20511788837
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd3ff4c3d03c43f13cf400c0c300f000c03300fc00cc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3f3bfce30fff0e333bff2fccbcf2f03bcce
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 20511788897
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f00330c3d
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfffce00fcc3f333bcceffcbc0efc38fce
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 20511788937
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c8c3d3cf4cfd03300f100c033003c03f1
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfceff38c3ffc38ccef3cbff2f03bcce
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 20511788957
noncomputable def c1656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d3c0f430f10f3c403f1033300331000c00cf00033000f1
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccbf0323f0cbfc320c3f43cfd3f0f4f33d3fcf4f032
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c1656tll c1656tlr
noncomputable def c1656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc38f00e3f038f30eff3cbf3f23fccbff32fc3cbfff2
noncomputable def c1656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc3c3f00cfc333f3cf38ffce3c3383cce3f338303f
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1656t⟩
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  decide +kernel
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  decide +kernel
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 20511788977
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf3233f4ffdf0c83f130f40cc00c00f003c4f3d
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3f3bfce30fff0e333bff2f3c83f2f03bcce
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 20511789037
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf4cfd0fc40fc03c4c3d30f3cf0ffc3f3000c3c3003c0f3c
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cfffcef338fce30ffc0efc3bcf2f0cbf32ffc8cce
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 20511789057
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f003f0c3d
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce30fc33f333bcceffcbc0efc38fce
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 20511789077
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf233f4ffdf0c83f130f40fc00c00f003c4f3d
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3fff3803f30fcccef338f0e303bc0efc38fce
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 20511789097
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f003f0c3d
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce30fc33f333bcceffcbc0efc38fce
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 20511789137
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c8c3d3cf4cfd03f00f100c00f00fc03f1
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfceff38c3ffc38ccef3cbff2f03bcce
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 20511789157
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f003f0c3d
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce30fc33f333bcceffcbc0efc38fce
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 20511789177
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc8f3d33f4ffd03c43f100c00f003f0c3d
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfceff38c3ffc38cce0fcbff2f03bcce
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 21791788817
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0cffcf2ffc8cce3cf7c3200c00f130f7f32
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 23071788817
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0cffff2f3c83f2333bc32fcc8c3d00c00f13cf40f2
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 24735788817
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30cfcccef3cbff23f38f3df0c80f100c033030f7f32
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 25375788817
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff23ff7c32fcc8c3d3cf40f100c03f00fc4cfd
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3f330fc33f3f3bfcefc38ccef3380f3
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 550188897
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00fc3203f8cfe03c4c3d00c0c0cf030c32
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 1062188897
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec0cfc323ff7ffd33f80f130f7cf000c0cf0f0303fd
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 3951788817
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c8c3df0f7032c3c4cf100c303003c7cf1
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe300fc0f0ffb3fec0f8cfef3f8ffe
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 4591788817
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cb03ec0cbc3233c8c3d33f40f100c3c30c3c7cfd
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33f0cfc0fcff8ffe33fbcfe0ffbffe
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 6191788817
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f03ccfefff7c32f3f8c3d0ff7cf000c0cf003c4ffd
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 7727788937
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3233f80f100c000c3030c3d
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 7727788997
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfe003cc3d00c0c0c03c7c32
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 7727789137
noncomputable def c1676tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0fc3c3ccf0ff3c0c0f0f03c000c003f003fc03c3c
noncomputable def c1676tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0320f0f433fd0fff40ff10f3f003fc003c4303d
noncomputable def c1676tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1676tll c1676tlr
noncomputable def c1676trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf3fe3fff8f00f3c3f83cfe3ccc8ff320c3f8fcfe
noncomputable def c1676trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcffc33ffccffcf3cff0fff03cf30ffcc3fff0f
noncomputable def c1676tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64527) c1676trl c1676trr
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1676t⟩
theorem c1676tll_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tll.values = true := by
  decide +kernel
theorem c1676tlr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tlr.values = true := by
  decide +kernel
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1676tll c1676tlr (by decide +kernel) c1676tll_closed c1676tlr_closed
theorem c1676trl_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676trl.values = true := by
  decide +kernel
theorem c1676trr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676trr.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64527) c1676trl c1676trr (by decide +kernel) c1676trl_closed c1676trr_closed
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 7727789197
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33ff0f033cffef3c8cfef03fc3230f4f3d3cf00300cc0c3c03c7f32
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 11951788817
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303fc3200c00f130f4cfe
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 20527788897
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3233fb03f03c4c3d00c0cf033303fd
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 20527788937
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8c3d3cf4fcc00c030c33300f1
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcffef3cbff233fbc3f
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 20527789137
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff103ff03ffc3fff003fc0cff030fc000c00ff03c3f0f3fc
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfffffff3c0fff03ffc3fcf0fe3cff8f0320cff43ffd0c3f8fffe
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 20527789157
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3233f8c3d00c0cfc03c43fd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 24751788817
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f0cbf32f3c8c3d00c033003c4f3d
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f3ff83c3f0fccff
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 25391788817
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffe03fccf0fe3c0c830fe3cff8303d0cff400f1000c00ff003fc43ffd
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 2) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 246188997
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30303c83f233f8c3d00c03cc03c7c32
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 438188997
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff8303f3cbff233f8f3df0c80f100c03cc30f7f32
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 566188997
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333f8ffe0fc80f2f3cbff2f0c8f3d00c80f100c03cc30f7f32
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 630188997
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0ccfef3cbff23ff8f3df0c80f100c03cc30f7f32
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 758188997
noncomputable def c1689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0ccc3fdf0c8cfe0f300f100c0cf03fc0c3d
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  decide +kernel
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 1142188997
noncomputable def c1690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff8333f3cbff233f8f3df0c80f100c03cc30f7f32
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1690t⟩
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  decide +kernel
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 1206188997
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff8333ffcbcf20fc8cfefcc8f3df0c80f100c03cc30f40f2
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 1270188997
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33ffbff233f8333fcc8f3df0c80f100c03cc30f7cf2
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 118189197
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3233f80f100c00fc0ff0c3d
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 182189197
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c3f0c8c3e33f8c3d03f43fc00c00fc03c43fd
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 438189197
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0fff2fccbcf233f8c3d3cf43fc00c033003c7c32
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 566189197
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f8ffe0fc80f2f3cbff20cc8f3df0c80f100c03fc30f7f32
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 630189197
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33ffbff233f8003fcc8f3df0c80f100c03fc30f7cf2
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 886189197
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfe3ff8c3d00c03fc03c7c32
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 1206189197
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f233f8c3d00c03fc03c7c32
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 1270189197
noncomputable def c1700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3f0c8cfe03c40300ff0c3d
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  decide +kernel
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 1343788837
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3233f80f100c000c0330c3d
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 1343788897
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfe003cc3d00c00cc03c7c32
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 1343788937
noncomputable def c1703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cfffcbf32f3c8cfe3cf40f130f40cc00c03300f33c32
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  decide +kernel
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 1343788957
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c00ccc330f31
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ccfe30f7c3df0cbcfe
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 1343788977
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccfe3ff83f203cbcf2ffc83323cf7c3203c403003303cc30f7f32
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 1343789037
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f40fc03c70f100f303c00c0c30f0c0c3c
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f0cf333c3cff0f8cfe33f7c3230f80cf
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 1343789057
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cff0c8cfe03c403003f0c3d
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 1343789097
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0ff0c8cfef3f83cf
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 1343789137
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d0ff33fc03c703c03f03f000c0cf03fc30fc
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cffefff8ccff0f8cfe0ff4ffdf0cbcfe
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 1343789157
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7cf10fc4ff1c3f00f100c303c03f0cf1
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cff0f8cfe33f7cfdf0cbcfe
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 1343789177
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0c83f233f80f100c00fc0ff0c3d
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 3007788817
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8c3203f43fdf0c8c3d0cf40f100c033000f4f3d
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0ff8ffe0f0cf3e03fbff2f3c8ff230f8cfe
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 3647788817
noncomputable def c1713tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c73ff03ffc3fff033fc3cff0000c00ff0c3fc03ff0
noncomputable def c1713tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f4fff1fffc4003df3fc43ff103fc70ff133fc73ff1
noncomputable def c1713tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1713tlll c1713tllr
noncomputable def c1713tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff4c3fdf0ff433fdf03f403fd003f700fd303f703fd
noncomputable def c1713tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffd0fff73ffd3fff4cffdfcff40ffdc3ff7cffd
noncomputable def c1713tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1713tlrl c1713tlrr
noncomputable def c1713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1713tll c1713tlr
noncomputable def c1713trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffb30fe3c3fbf0fe003fb00fe3c0c8303ecc0f830fe
noncomputable def c1713trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3ffff803f3c0fcf3ffe3cffbf3fe0fff8fffe
noncomputable def c1713trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c1713trll c1713trlr
noncomputable def c1713trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3cc3cff0f3c33cff033c03cf0033f00cf3033f03cf
noncomputable def c1713trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c1713trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c1713trrl c1713trrr
noncomputable def c1713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1713trl c1713trr
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1713t⟩
theorem c1713tlll_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tlll.values = true := by
  decide +kernel
theorem c1713tllr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tllr.values = true := by
  decide +kernel
theorem c1713tll_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1713tlll c1713tllr (by decide +kernel) c1713tlll_closed c1713tllr_closed
theorem c1713tlrl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tlrl.values = true := by
  decide +kernel
theorem c1713tlrr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tlrr.values = true := by
  decide +kernel
theorem c1713tlr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1713tlrl c1713tlrr (by decide +kernel) c1713tlrl_closed c1713tlrr_closed
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1713tll c1713tlr (by decide +kernel) c1713tll_closed c1713tlr_closed
theorem c1713trll_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trll.values = true := by
  decide +kernel
theorem c1713trlr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trlr.values = true := by
  decide +kernel
theorem c1713trl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c1713trll c1713trlr (by decide +kernel) c1713trll_closed c1713trlr_closed
theorem c1713trrl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trrl.values = true := by
  decide +kernel
theorem c1713trrr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trrr.values = true := by
  decide +kernel
theorem c1713trr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c1713trrl c1713trrr (by decide +kernel) c1713trrl_closed c1713trrr_closed
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1713trl c1713trr (by decide +kernel) c1713trl_closed c1713trr_closed
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 4287788817
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff83c333fbff203f83fefcc8f3df0c80f100c033030f7cf2
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 5247788817
noncomputable def c1715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033fc3200c00f130f4cfe
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1715t⟩
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  decide +kernel
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 5567788817
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf000c00f033fc3200c00f130f4cfe
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 5887788817
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33f8033003c0fdf0c80f100c0c3030f4c3e
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 6207788817
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf0c8c3d3fc7ff133f70f10fc70f000c00f003c73f1
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c03333fbcfe003f0cf
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 7743788817
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83cff3cbff233f8f3df0c80f100c033030f7f32
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 9023788817
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0323c3c8f3fd0fcf4f0fd3fff43ff10c0f400f1000c00f310cfc4333d
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf3ff3c03cfffff8f0cf3cf3c33fefcff830fe3ffcbf03efc3f83ffe
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 10303788817
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83cfffcbcf20fc8cfefccbc320cc8c3d00c00f13cf40f2
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 11647788817
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c8ffd3cf4cfdf0c80f10fc40f000c03300fc0c3d
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0c0c30f333cffefff8cfef0fbf3ef3f8003
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 11967788817
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3cfffc8cfe3ffbc32fcc8c3d00c00f13cf7cf2
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 12287788817
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330f3fc3233f8ffe03c4c3d00c0cf03fc03fd
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 12607788817
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff23ff7c32fcc8c3d3cf40f100c00f00fc4cfd
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3330c3cccf3ffbffefcf8cfef3f8033
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 14143788837
noncomputable def c1726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffc3233f83ff03c70f100c300c3330c3d
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1726t⟩
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  decide +kernel
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 14143788937
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ffffcbf32f3c8cfe3cf40f130f4ccc00c030c3f33c32
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 14143788997
noncomputable def c1728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3233f833f03c4c3d00c0cf033303fd
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1728t⟩
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  decide +kernel
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 14143789037
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c4c3d33f4cfc00c3c30f0f3cfc
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 14143789057
noncomputable def c1730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffcc3df0f7cfc00c0cfc03c7c32
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  decide +kernel
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 14143789077
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcfff0c80f130f4cfc00c3c3cf3f3c3e
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 14143789137
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe33fc3fff0f8cfe33f4ffdf0cbcfe
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 14143789157
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3233f8c3d00c0cfc03c43fd
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 14143789197
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fff0c8cfe03c403033f0c3d
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 15423788817
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcfff0c8cfdf3f4c3d00c00f1f0f7c3e
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 16703788817
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x33f83ff30f403003c7c32
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 18047788817
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8c3df0f4cf100c303003c7cf1
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc03f0ffcff
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 18687788817
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcfdf0c8c3d00c3c3003c4cfd
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 20543788837
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c43f130f40cc00c03f000303cc
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffcfef0cbc3e33fbffe
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 20543788857
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd03c43f100c03f00f30c3d
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3fff3f8ffe30fbc3e33fbffe
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 20543788897
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f00f303f1
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffef0f8cfef3f80ff
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 20543788937
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdf0c8c3d3cf4cfd0f300f100c03300fc03f1
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffefff8cfffcf8cfef3cbff2f0fbcfe
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 20543788977
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf3233f4ffdf0c83f130f43cc00c03f003c4f3d
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff3ffbffe33fff3e33fbff2f3c83f2f0fbcfe
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 20543789037
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c3d3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccfef3fbc32f3f4ffdf0fbffe
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 20543789057
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff8ffd30f4cfd03c40300fc03fc0fc7c32
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 20543789077
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f00ff03f1
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcffef0f8cfef3fbffe
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 20543789097
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff8ffd30f4cfd03c40300fc03fc0fc7c32
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 20543789137
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff8ffd30f4cfd03c40300fc03fc0fc7c32
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 20543789157
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff8ffd30f4cfd03c40300fc03fc0fc7c32
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 20543789177
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4c3d33f40f100c03f00ff03f1
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffcfe0fcbc3e33fbffe
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 21823788817
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefffbc320ff4ffd30f403003c43f133f7c3e
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 23103788817
noncomputable def c1752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe30f403003c7c32
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1752t⟩
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  decide +kernel
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 24767788817
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffccfef3cbff23ff8f3df0c80f100c033030f7f32
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 25407788817
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffe33fbcfe0fcfc3233f4ffd0fc40300fc00f130f7c3e
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 1731148877
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c300c0cc4f31
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0c3333fc3230f7c3d00c80c3
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 1795148877
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccb00323c0c8033203c3000f1000c0c00c00c30303d
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03c303f0c30cf03fc8c0c3003c80cf200fc80cc3
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 2) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 1667148897
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3230f7c3d000f0f133c700c00c303003c7cf1
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 2499148897
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f130f7c3203303cc00c000cc0300f1
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033cccf0f3cff3c3cc3f3cfcc00f
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 1667148977
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf70cc03c4c3dc03030c00c0330003330c
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333ff3230cbc323ccbcf2
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 1731148977
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccff0c803230c80c330f40f133c700c00c000c0cc7c3d
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 1795148977
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f130f4f3d0c3330c00c000cc0330cc
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333ff32f0c83323ccbcf2
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 1859148977
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f130f4f3d0c3330c00c000cc0330cc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c3033cccff3c8003f0c8f32fcc8303
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 2435148977
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f3f0c83f20fccc3d00cb00c00c000c03c4c32
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 1667148997
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0c8003300c0f100c000cc030c3d
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 1295949137
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cccfcff7c32333b0f130f703c00c0cf003c43fd
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 1327949137
noncomputable def c1766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c4cf1f3c7cf000c303033c303c
noncomputable def c1766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3fbc0f333fc320ff4ffdfff4cfe
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tl.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766tr.values = true := by
  decide +kernel
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 1539149177
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf033cccf0fc80f233c83c330f43fc03c703c00c003c03f3c32
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 1667149177
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43fccff00f1ccf00fc00c0330c0f30fc
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cf0fc8ff2fcc8cf2f3cbff2
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 1795149177
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3df0cb3fc03c4c3d03f30fc00c303cccf03fc
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c30f0cccf0fc8ff2fcc8cf2f3cbff2
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 1859149177
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3df0cb3fc03c4c3d03f30fc00c303cccf03fc
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3030f0cccf3fcbff233cbcf20fc8003
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 2179149177
noncomputable def c1771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cff233c83f20fccc3dcff00f1c3f0030c0f00fc0ff3c32
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1771t⟩
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  decide +kernel
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 2435149177
noncomputable def c1772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333c3cf33c83f20fcc0f130f40fc00c303c0ff3c32
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1772t⟩
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  decide +kernel
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 1667149197
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc3f33fc03c433c00c0330c0f333c
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf330cfc3333fff2f0cbf32f3c80c3
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 4876748817
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1c3fc400f13cfc3f3f0c03c7c3f00cfc303f0000c003f030fc333f0
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffdccff4f3fdfcff7fff10c0f73ff1f3fc43ff13ffc433fd
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0038c0ce3c0cb000e3003bfffd000cb3ffdf3ff43ffd3fff70032
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33f30cfc03ccc0f3f03ccf3cefcf3833ce3c33bf0ceccf3800f3
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 2) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 4879948817
noncomputable def c1775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffd30f4cfdcfc4ff1ffc7cfd
noncomputable def c1775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1775tll c1775tlr
noncomputable def c1775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00cfcce0f38fcef0380cef0c800ec038cce
noncomputable def c1775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cccff33c3cfc03c0cf03cf0f3003f0cf
noncomputable def c1775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1775trl c1775trr
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1775t⟩
theorem c1775tll_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tll.values = true := by
  decide +kernel
theorem c1775tlr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tlr.values = true := by
  decide +kernel
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1775tll c1775tlr (by decide +kernel) c1775tll_closed c1775tlr_closed
theorem c1775trl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trl.values = true := by
  decide +kernel
theorem c1775trr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775trr.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1775trl c1775trr (by decide +kernel) c1775trl_closed c1775trr_closed
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 4252748817
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f3230f4f3d00c033003c4032
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333f30e003b00e0c3b0ce
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 4892748817
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf2f0c803230c8f3233f4c3d3cf40f100c03f00fc4ffd
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf033cccfff3bccecf380f3fc3b30e3c3bc0ec038c0e0c3b0ce
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 3894349097
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc32c0f8cfe03c4c3d00c0cf00ff03fd
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 4284748817
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fcbf3233cbcf230f4f3d00c033003c7c32
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cfc3f83fec0fb33e03fb3fe
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 4924748817
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ffdf0c8cf20fc4c3d00c03f003c4cfd
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffe0fccccff3f83fef0f80fe33f8ffe
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 5334348817
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f70f100c303003c4cf1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0c3f0c800e000f0c3
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 5507148817
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c003f0f7c32c03ccf1f3c40f100c3030c3c4c3d
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 5638348817
noncomputable def c1783tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff133c7cf10fc70f003c733000c303003c30f1
noncomputable def c1783tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8032c0cbc32fcf4cfd30f7c3d3cf7cfd
noncomputable def c1783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1783tll c1783tlr
noncomputable def c1783trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30ff0e000c3030c3b30efccbcf2f038f0e
noncomputable def c1783trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf333fccf0c3f30ff30c00fc03c0cf
noncomputable def c1783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1783trl c1783trr
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1783t⟩
theorem c1783tll_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tll.values = true := by
  decide +kernel
theorem c1783tlr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tlr.values = true := by
  decide +kernel
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1783tll c1783tlr (by decide +kernel) c1783tll_closed c1783tlr_closed
theorem c1783trl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783trl.values = true := by
  decide +kernel
theorem c1783trr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783trr.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1783trl c1783trr (by decide +kernel) c1783trl_closed c1783trr_closed
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 5654348817
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc8030e330c8fc3230cc83c3d300c800f1000c00c300c0f4f032
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f3303cc30f0c30f0cc3c300f0303c030c3cc3
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 2) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 6150348817
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc4cf1f3c43f1c3c00f100c303003c30f1
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c033c03cccff3f7c3230f7c3d33f7c0e
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 6172748817
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d0f0f433f103fc43ff100fc0c3f0000c0c0f0333c000f1
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c038f33200038300e000c8f0323f3f433fd3cff4fc32
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1786tll c1786tlr
noncomputable def c1786trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcceff33bf30e3c33bf0ceff038330e030383c0e3f038f30e
noncomputable def c1786trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33ccc0f30c3c30cfc03cf0cf3c30cf0333003ccc00f
noncomputable def c1786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1786trl c1786trr
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786trl_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trl.values = true := by
  decide +kernel
theorem c1786trr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786trr.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1786trl c1786trr (by decide +kernel) c1786trl_closed c1786trr_closed
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 2) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 6182348817
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c3c3003c00f1
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333fc3230f4cfdf3f7c3e
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 6204748817
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffd3c0c8303d3c3f433fd003c433f1000c0c0f003fc00ff1
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f0c33cfffec00cc0ff33cff80ffefc0f8f0fe0cff83ffe
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 2) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163
