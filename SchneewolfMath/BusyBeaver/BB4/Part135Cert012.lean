import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part135
noncomputable def c1646M : Machine 4 := unpackMachine4 270659217
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfdf0040c100c0cf0f3c30c1
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc0ef038003ccc8f323ff7ffd0ccbf32
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 4430659217
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f4c3d03070c1f3c003030c0cf0f007c3d
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0ff00f003300c00f3038f32fcc833200cb032cccbc0e
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 17230659217
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfdf3f43fdf0040c100c3c3033c3c3d
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff00c03f30ff0030cc8c0ef038c03
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 718659217
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010304cf000c0c30f3c30c1
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ec0ccf32fcc8c0efff43320ff73fd3ff7332
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 846659217
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff70c1f0f4cfdf3c3c0100c3c3033c00c1
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cff32303bc0e0ccb3323ff7ffd30c8f32
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 910659217
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff7c3d33f7cfdf0040c100c0cf0f3c30c1
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc0ec0ccc333ccbf32fff4332ccc8c0e
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 1166659277
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4c3df0f70fd0307c0cf004cf000c0c30f3c30c1
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec0cfcf2fcc8cf23038332cccbffdcff4ffdc0c8f32
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 1166659297
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b033f3c833233c8c0e33f40c1f0f7c0c00c0cf0f0043fd
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 1166659477
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c1f0f7c3c00c3c3033c3c01
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc0ef038cf20ff7c320ccbcf2
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 5070659217
noncomputable def c1655tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40c1c307cf000c0c3033c3c01
noncomputable def c1655tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c1655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1655tll c1655tlr
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3c00f33cfcf30f3f0cef0380cefcc8332ccc8f32303b033
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1655t⟩
theorem c1655tll_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tll.values = true := by
  decide +kernel
theorem c1655tlr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tlr.values = true := by
  decide +kernel
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1655tll c1655tlr (by decide +kernel) c1655tll_closed c1655tlr_closed
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 17870659217
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323ff7ffd0ff4cfdf3f73fdc307c010304cf000c3c30f3c3c3d
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc0fccf3f3cc3fff33bc0e333bf32ccc8f32303b033
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 85059297
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0040c1c30700c3033cf000c0cf00033c0c
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003fcc8c0ef038332ccc8ffd0ff73fdfff4f32
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 213059297
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdf0f40fdc307c010304c3d303000cc030cf000c0c30f3c3c0c
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0033038f32fccbc0e0ccbffd00cb3fdf3f43fd3ff7332
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 277059297
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0040c1c30700c3033cf000c0cf00033c0c
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003fcc8c0ef038332ccc8ffd0ff73fdfff4f32
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 725059297
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdc307c010304c3d303000cc030cf000c0c30f3c3c0c
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0333038f32fccbc0e0cc8ffdfff43fd33f7cfdcff7332
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 853059297
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40c1f033c01c30400cc030cf000c3c30f3c0c0c
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0ccc0e3ccbf32f038c320cc8ffd0ff73fdfff7332
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 917059297
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f70c1f0040c1f0f700c3033cf000c0cf00033c0c
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc033303bc0ec0cf3323ccbffdcff4ffd0ccbf32
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 1173059297
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f4c0c00c0cf00033c0c
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cfcf20cc80f233c8c0e
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 1301059397
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0003c30fd00ff40332fc00400c1000c030f00c030f03d
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 7701059397
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0003c30fd00ff40332fc00400c1000c030f00c030f03d
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 15381059397
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e000fc03320c3f403fd0003bf00100304300c000c030f00c004f03d
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 2) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 16661059397
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e000fc30320c3f403fd00ccbf0010030430f0000c0f0300c030f03d
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 2) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 21781059397
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e000fc30fd00ff40332fc00400c1000c030f00c030f03d
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 2) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 23061059397
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c038003f00ff40332003c800c13c0f4300c000c030f0fc00430fd
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 2) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 85059497
noncomputable def c1670tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f03fc30f000c3030ccc0cf0
noncomputable def c1670tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff07cc13f040c1f0f3c01fc04cc1
noncomputable def c1670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1670tll c1670tlr
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0fc033c0ff0e0c38f0e300cc0efff43320ff7f3d33f7cfd3ff7c0e
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tll_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tll.values = true := by
  decide +kernel
theorem c1670tlr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tlr.values = true := by
  decide +kernel
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1670tll c1670tlr (by decide +kernel) c1670tll_closed c1670tlr_closed
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 213059497
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdf0f40fdc307c010304c3d30f003cc0f0cf000c0c30f3c3c3c
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc033038f32fccbc0e0ccbffdc0cb3fdf3f43fd3ff7332
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 277059497
noncomputable def c1672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f70c1f0040c1f0f703c30f3cf000c0cf000f3c3c
noncomputable def c1672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00c003303bc0ec00f3323ccbffdcff4ffd0ccbf32
noncomputable def c1672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1672tl c1672tr
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1672t⟩
theorem c1672tl_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tl.values = true := by
  decide +kernel
theorem c1672tr_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672tr.values = true := by
  decide +kernel
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1672tl c1672tr (by decide +kernel) c1672tl_closed c1672tr_closed
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 725059497
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c3cf00403c00c3c3033c0c3c
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cc33233f7cfd0ff4c0e
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 853059497
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0f3c01030403c00c3c3033c0c3c
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cc332f3f43fdf0c8c0e
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 917059497
noncomputable def c1675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f038c330cc8cfd0ff4c0e0307c3cf00403c00c0cf030f3c3d
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1675t⟩
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  decide +kernel
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 2581059597
noncomputable def c1676t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03800cf00cc830fd00ff4000e000f7f00100304303c000c030f00c004f03d
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1676t⟩
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 2) c1676t.values = true := by
  decide +kernel
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 3861059597
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03800cf00ff403320003800c13c0f4303c000c030f0fc00430fd
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 7701059597
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3040cc1ff007f30100304303c0f0f030f0000c003300f3c3f001
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30e0033c03323c038fc0e0c3f43cfd3c0f4fc3d3ccf403fd
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261313) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261313) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 10261059597
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0033c30fd00ff40332fc00400c1000c030f00c0f0f03d
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 2) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 14101059597
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e003fc30fd00ff40332fc00400c1000c030f00c0f0f03d
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 2) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 20501059597
noncomputable def c1681tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a9492d07e4002a0241e9000ac1f37a4002b37cde9000380036900000000060000041f3180000137cc600003be63690
noncomputable def c1681tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa5337cdf91395c1f37e45e5707cdf91795dad07e45e564b41f92a94dad07e44e576b41f92a94c1f37e4
noncomputable def c1681tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1345820887012) c1681tlll c1681tllr
noncomputable def c1681tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c6da9d055307cd234154cdf348d000001b6a740003e632015e5737cdf92a9480002010000000c804154800048d
noncomputable def c1681tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a7307cd6f529cdad05bdcaf36b416f529c92d05bd002af98d2d529c80905bdcaf202416f72bc92d05bd
noncomputable def c1681tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818585781) c1681tlrl c1681tlrr
noncomputable def c1681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1345882896356) c1681tll c1681tlr
noncomputable def c1681trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1395dad6b415e56025ad0539592d6b415e564b5ad057958004b414a7337cd6f72bccdf35bd4e560012d053958096b41
noncomputable def c1681trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4e56f9bf335795da0fccdaa52f9bf336a94da0fccdaa52483f335395920fccd5e56483f335395da0fccd
noncomputable def c1681trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620774316865) c1681trll c1681trlr
noncomputable def c1681trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a736b5a0b929c92d682ecaf24b5a0b929c809682e00000190e080004c643820552001209b2bc809682e
noncomputable def c1681trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf9be75f2bcbe6f9af0000483e75f2bcda0f9af0553683e69c154be6f9a74a73683e6bd29cbe6f9af
noncomputable def c1681trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486669170734) c1681trrl c1681trrr
noncomputable def c1681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620744535245) c1681trl c1681trr
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486643074493) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x16b5896b00969be707ced6812d00120f9bed07920f0008f98c0018000), (unpackWindows 8 3 5 0xcaf294e400aaf2b4e560aa6a948000), c1681t⟩
theorem c1681tlll_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tlll.values = true := by
  decide +kernel
theorem c1681tllr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tllr.values = true := by
  decide +kernel
theorem c1681tll_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1345820887012) c1681tlll c1681tllr (by decide +kernel) c1681tlll_closed c1681tllr_closed
theorem c1681tlrl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tlrl.values = true := by
  decide +kernel
theorem c1681tlrr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tlrr.values = true := by
  decide +kernel
theorem c1681tlr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818585781) c1681tlrl c1681tlrr (by decide +kernel) c1681tlrl_closed c1681tlrr_closed
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1345882896356) c1681tll c1681tlr (by decide +kernel) c1681tll_closed c1681tlr_closed
theorem c1681trll_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trll.values = true := by
  decide +kernel
theorem c1681trlr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trlr.values = true := by
  decide +kernel
theorem c1681trl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620774316865) c1681trll c1681trlr (by decide +kernel) c1681trll_closed c1681trlr_closed
theorem c1681trrl_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trrl.values = true := by
  decide +kernel
theorem c1681trrr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trrr.values = true := by
  decide +kernel
theorem c1681trr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486669170734) c1681trrl c1681trrr (by decide +kernel) c1681trrl_closed c1681trrr_closed
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620744535245) c1681trl c1681trr (by decide +kernel) c1681trl_closed c1681trr_closed
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 2) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486643074493) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 21781059597
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd3c3f4f03d0030403c1fc0f4f03cfc0f033f0000c030f00c0f3f001
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fc00ff3c03bf00e0c3fc0ffd00cc8f3fd00ff433fdfcff40f32
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 2) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 23061059597
noncomputable def c1683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d0fff3f0010030430fc000c030f00c0f033fc
noncomputable def c1683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc00ff00ffc0ff200ff4033200fc8f00e
noncomputable def c1683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1683tl c1683tr
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1683t⟩
theorem c1683tl_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tl.values = true := by
  decide +kernel
theorem c1683tr_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683tr.values = true := by
  decide +kernel
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 2) c1683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1683tl c1683tr (by decide +kernel) c1683tl_closed c1683tr_closed
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 1502659217
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d3307f010307cc133c33303cc0c3000c30300cc3c01
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000cf0efc3800ff03833230383fd03f4cfd00c830e
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 1566659217
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f430c13c0f7f001000c0c0300c3c000c1
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c00c30003c0c0300cc8f00e00c380303
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 2) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 1694659217
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3d0304cc1f304cf0f00433000c3030ccc3f01
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ff0e000c00ff03830e0ff43323038f0e
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 2142659217
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7c3dfcf4cc1fc040c1f307cf0fcc0cf00cc0030c0c3c30ccc3c01
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c3803330383323ccbffd0ff4ffd30cbc0e
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 2206659217
noncomputable def c1688tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b44c3cf3cf8000978f3e065c1b44c0003cf806d13003cf3e0005d4000119480000000000c01b44c00000f100001c00033c40025e00f81970
noncomputable def c1688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x93e06607925b44f3cf80c400170000cb3d0005c0119814496d10003e031000000003100405cb00000b0d0000000cf5c7496d100f3e031
noncomputable def c1688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 407691180639233) c1688tll c1688tlr
noncomputable def c1688trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x911981b4b000019812240c0000660709030005c011250bc025b3cf81c46000020660709805cb0001122e0096c03e0711800001198125e
noncomputable def c1688trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x96cf819460c000981981b730096c0119460c00093e071e6f25b440004319c96d100f80c6725b44f3e0319c000911981b73
noncomputable def c1688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40828934987) c1688trl c1688trr
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3213058) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x8198046603cf8003e03e06401193cf3c03cf0003c00040000c0000), (unpackWindows 6 3 6 0x96c001725b4405cb000240000), c1688t⟩
theorem c1688tll_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tll.values = true := by
  decide +kernel
theorem c1688tlr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlr.values = true := by
  decide +kernel
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 407691180639233) c1688tll c1688tlr (by decide +kernel) c1688tll_closed c1688tlr_closed
theorem c1688trl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trl.values = true := by
  decide +kernel
theorem c1688trr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trr.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40828934987) c1688trl c1688trr (by decide +kernel) c1688trl_closed c1688trr_closed
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3213058) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 2334659217
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d0f07fc13307f010307cc13fc00f033c033000c3030ccc3c01
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0ffc3830e3c38033303bffd0cc83fd33f7cfd3ff7c0e
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 2526659217
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdf0f7f3df3040c13307fc1f004cf03fc033000c3030ccc3f01
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03cff0e00cc3f30c38c0ef03bffd0ff4ffd0cc8f0e
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 2590659217
noncomputable def c1691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f7c010304c3d33c000100c0c30f0c3001
noncomputable def c1691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc0ef03800f30cbc32f3f43fd00c8332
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
noncomputable def c1692M : Machine 4 := unpackMachine4 3870659217
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfdc307c010304cf000c0c30f3c0c3d
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f003cc0ef03b00f3cc8332ccc80323ff7ffdc0cbf32
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 5214659217
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff4ffd33f7cfd0ff40c1c307cf000c0cf0f007c3d
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc00c00fc03cc0ef038f320ccb332fcc8003
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 5342659217
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f7c3d03f4cfdc307c010304cf000c0c30f3c0c3d
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f003c003c00f00f3038f32fcc8332fff4032cccbc0e
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 5534659217
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fd33c3c0100c0c30f0c00c1
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc00c00f303fc0e0ff43323038003
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 5854659217
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfdc307c010304cf000c0c30f3c0c3d
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f003c033c0cf00f3038f32fcc83323ff7ffdcccbc0e
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 5982659217
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd3ff7cfdf0f4cfd0ff7c010304cf000c3c30f3c30c1
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f00cf033c03ff32303b33230c83323ccbc0e
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 6174659217
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40c10f07c3df3c0ff000c00f033c3c01
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f033003cc0f303bc0e3ff7ffd0cc8033
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 7710659237
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0c03c30fd00ff40332fc00400c1000c030f000030f03d
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 2) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 7710659257
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7c010007001030400c3033c3000c0c3033c3c0c
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f303bc0e003cc32f0c83fd33f7cfd00c8332
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 7710659277
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03dfc00400c10c0f4000c000c030300c3c0f001
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf00e0003c03320c3f403fd000c8300e
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 2) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 7710659337
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc0e0ff4332f03bc3df0040c1303003033c000cf030cfd
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 7710659357
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d3c007f00100304000c000c030300c3c00001
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c038f00e0003c0032003f430fd00ff40332
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 7710659377
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03dfc00400c10c0f4000c000c030300c3c0f001
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf00e0003c03320c3f403fd000c8300e
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 7710659437
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3cf0040c133c003c00c0c30f0c0c3c
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc0e003cc0f0ff433203f4cfdf3f4c0e
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 7710659477
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c010307c3d00f0c3c00c3c3033c3c3c
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff03800f303c3320ff4c32f0c8c0e
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 7710659537
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff3ffcf3f00fc33f03fc30f0ff000f0cf000c00f00fc3c3c
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff038332303800f3ff7cfd0ff7c3d03043c133f7ffd
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 7710659557
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0040c130f4c3c00c0cf000f3c3c
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff03800f303c33233f7cfd0ff4c0e
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 9182659217
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40c100f4c3d0004c0100c0c3033c3c01
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0038c0e0ff40320ccbc0e
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 9374659217
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40c100f4c3d0004c0100c0c3033c3c01
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0038c0e0ff40320ccbc0e
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 9822659217
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd030403d30f40013007c3000c0c3033c3c01
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff038033003c3320038032f3f43fd30c8c0e
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 10014659217
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fd00f40c10f04c3d3004ff000040f000c0c3033c3c01
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c033303bc0e003c0320cc8ffdf3f43fdfff400e
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 10462659217
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c0100c0c3033c00c1
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303cc0e00c8332003bc0e
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 10654659217
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c0100c0c3033c00c1
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000c00f303cc0e00c8332003bc0e
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 11102659217
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fd33c3c0100c0c30f0c00c1
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f0038c0e00c8c320ccbc0e
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 11294659217
noncomputable def c1716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd0f04c3df0f4ff0f0040f000c0c3033c00c1
noncomputable def c1716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff038033003c332003bffd0ff4ffd00c8c0e
noncomputable def c1716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1716tl c1716tr
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1716t⟩
theorem c1716tl_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tl.values = true := by
  decide +kernel
theorem c1716tr_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716tr.values = true := by
  decide +kernel
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1716tl c1716tr (by decide +kernel) c1716tl_closed c1716tr_closed
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 11742659217
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c0100c0c3033c00c1
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc0e00c83323038003
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 11934659217
noncomputable def c1718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000cc0ef03800f0ff7c3d33f7c0100c0cf00304332
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  decide +kernel
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 12382659217
noncomputable def c1719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c0100c3c3033c00c1
noncomputable def c1719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc0e30c83323038033
noncomputable def c1719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1719tl c1719tr
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1719t⟩
theorem c1719tl_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tl.values = true := by
  decide +kernel
theorem c1719tr_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719tr.values = true := by
  decide +kernel
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1719tl c1719tr (by decide +kernel) c1719tl_closed c1719tr_closed
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 12574659217
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f43c1f0f4cfd3fc3c0100c00f033c00c1
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00cc00f303cc0e3ff7ffd0ccbc0e
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 14110659217
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0304c3df0f4cf000c0c30f0c3c01
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0ef3f43fd0ccbc0e
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 15582659217
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fd3007c0100c0c3033c00c1
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f000c03f30fcc0e00c8332003bc0e
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 15774659217
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30ffc0e0038c0e000c3fdf0f4cfdf00403033c0c010304332
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 16222659217
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0307c3d33f4c0100c3c3033c3c01
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00cc03f30fcc0e30c8332003bc0e
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 16414659217
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40c10f07c3d3fc0c0100c00f033c3c01
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03300fcc3f0038c0e3ff7ffd0ccbc0e
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 16670659217
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c0100c3c3033c00c1
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc0e30cbc320ccbc0e
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 18014659217
noncomputable def c1727tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0133c33f03fc333000c30300cc30f0
noncomputable def c1727tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3dfcf4fc10304cc1f307fc1
noncomputable def c1727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1727tll c1727tlr
noncomputable def c1727trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c383320ff4ffdfff4c0e
noncomputable def c1727trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf03000cc03f00ff03
noncomputable def c1727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1727trl c1727trr
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1727t⟩
theorem c1727tll_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tll.values = true := by
  decide +kernel
theorem c1727tlr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tlr.values = true := by
  decide +kernel
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1727tll c1727tlr (by decide +kernel) c1727tll_closed c1727tlr_closed
theorem c1727trl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727trl.values = true := by
  decide +kernel
theorem c1727trr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727trr.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1727trl c1727trr (by decide +kernel) c1727trl_closed c1727trr_closed
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 18142659217
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdc3f7c3d03f4cfdc307c010304cf000c0c30f3c0c3d
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f00fcc03f00f03f3038f32fcc8332fff7032cccbc0e
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 18654659217
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c0100c3c3033c00c1
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc330cc8c0ef03bc33
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 18782659217
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c0100c3c3033c00c1
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc330cc8c0ef03bc33
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 20510659237
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c038303f0c3f403fd00ccbf00100304000c000c030f000330f03d
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 2) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 20510659297
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf07c3df333c010304ff00330cf000c00f0f3c0ccc
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0e00ff03ffff4332f3f43fd3ff4c0e
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 20510659337
noncomputable def c1733tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3030cf000c033003c0ff0
noncomputable def c1733tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04ccc3c33f0c0333ccc
noncomputable def c1733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1733tll c1733tlr
noncomputable def c1733trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7f3d0f07fc1f0f4cfd
noncomputable def c1733trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcf0e0cc8c0ef03bf0e
noncomputable def c1733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1733trl c1733trr
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1733t⟩
theorem c1733tll_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tll.values = true := by
  decide +kernel
theorem c1733tlr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tlr.values = true := by
  decide +kernel
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1733tll c1733tlr (by decide +kernel) c1733tll_closed c1733tlr_closed
theorem c1733trl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733trl.values = true := by
  decide +kernel
theorem c1733trr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733trr.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1733trl c1733trr (by decide +kernel) c1733trl_closed c1733trr_closed
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 20510659377
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00e0c0fc30fd00ff40332fc00400c1000c030f000330f03d
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 2) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 20510659437
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0040c103f0cfcf3f0ff030f00f000c3c3033c3c3c
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f303bc0e00fcffdfff7cfdf0f4cfd0ff4332
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 20510659457
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c130f7cfcf0040c13fc00fc00c00f033c0cfc
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc0ef03803f3ff7ffd33f7cfd0ff4332
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 20510659477
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0f7cfcf0040c13fc00fc00c00f033c0cfc
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0e00fcc3ffff4332f3f43fd3ff4c0e
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 20510659497
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0f7cfcf0040c13fc00fc00c00f033c0cfc
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0e00fcc3ffff4332f3f43fd3ff4c0e
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 20510659537
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c010304ffcf3f03fcfff0ff003f0cf000c00f00fc0cfc
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f303bc0e00fcffdfff7cfdf0f4cfd0ff4332
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 20510659557
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1f0f7cfcf0040c13fc00fc00c00f033c0cfc
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc0e00fcc3ffff4332f3f43fd3ff4c0e
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 21790659217
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc0e0ff4332f038cfdf0f40fd030403033c3c0130f7cfd
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 23198659217
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c303f00cc8f00e00338f03d0c3f7f001000c030f00030403fd
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 2) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 23454659217
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f7f30100307f001000c00c300c3c3fc01
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc00ce00c0cf00e0c3f403fd00cc8fc0e
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64573) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 2) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64573) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 23646659217
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd00304f03d3f0f7fc01000c030f0fc007f301
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc0c0300c0c00ce00cc8f00e3f0380003
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 2) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 23774659217
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc303f00cc8f00e00338f03d0c3f7f001000c030f00030403fd
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 23838659217
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f4fc3dfcc0400c10c3043c01ff0043001000c030f0fc0043301
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc303f003380033030cc0c0e3f038000e00ff403323c038030e
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 24158659217
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f4fc3dfc3040cc1ff307fc01fcc043cf0000c030f0fc00400c1
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fcf30e00338033300cc8f00e0c3f43cfd00ff4fc0e
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 2) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 24286659217
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33d0c3f4f03dfc307fcc13f0f7fc01fcc043cf0000c030f0fc00400c1
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3f033cc03f303fccf30e00338f00e00ff403323f0380333
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 24734659217
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff43fd3ff4cfdf0f7f3df3f7cc1fc040c13fc00300cc0cf0f007fc1
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0c30f0cf0e303bc0efc38c3f
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 25182659217
noncomputable def c1750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff040c1f307c0100c0cf03fc3f01
noncomputable def c1750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bffd0cc83fdfcf4cfdf3f4ffd
noncomputable def c1750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1750tll c1750tlr
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0cfc0fff3fcc3f0fcc03f3f38f0efc38cce03cfc3f
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1750t⟩
theorem c1750tll_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tll.values = true := by
  decide +kernel
theorem c1750tlr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tlr.values = true := by
  decide +kernel
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1750tll c1750tlr (by decide +kernel) c1750tll_closed c1750tlr_closed
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 25374659217
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfdf0f4cfd0ff7c0103043f000c0cf03fc03c1
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3303bc0e0fcfc3f
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 43459217
noncomputable def c1752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbc32f3f43fd0cc80c1f0f4cf000c3c30f004cfd
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1752t⟩
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  decide +kernel
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 110659277
noncomputable def c1753tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30700cf004cf000c303030c3cf0
noncomputable def c1753tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d3307cc130f40fd
noncomputable def c1753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1753tll c1753tlr
noncomputable def c1753trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323cc8032cff4ffdfff4332
noncomputable def c1753trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf3ef0f833eccfbf3e
noncomputable def c1753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1753trl c1753trr
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1753t⟩
theorem c1753tll_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tll.values = true := by
  decide +kernel
theorem c1753tlr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tlr.values = true := by
  decide +kernel
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1753tll c1753tlr (by decide +kernel) c1753tll_closed c1753tlr_closed
theorem c1753trl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753trl.values = true := by
  decide +kernel
theorem c1753trr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753trr.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1753trl c1753trr (by decide +kernel) c1753trl_closed c1753trr_closed
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 110659297
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdf0f4cc1f304cfd030700cf004cf000c3030f3c30c1
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3fcfb33e3cf8003f0fbf3230fb332fff43323cc833e
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 110659477
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff7c3d3307cc133f40c1c0f3c0133c0030c0c3c30f3c30c1
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc33cf833eccfbf3e30f8f32fcc8332fff4c32cccbc3e
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 110659497
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdf0f4cc1f304cfd030703cf004cf000c3030f3c30c1
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3fcfb33e3cf8c03f0fbf3230fb332fff43323cc833e
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 238659217
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd30f7c3d03f7c010304cf000c0c30f3c30c1
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc033ccbf3230fb0320cc8ffd0ff73fdfff7332
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 302659217
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff7c3d33f7cfdf0040c100c0cf0f3c30c1
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3e000f0033ccbf32fff4332ccc8c3e
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 430659277
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f4c3d03070c1f0f4c0cf030cf000c0c30f3c3c01
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00ff32ccc8f3230fbffdc0cb3fdf3f43fd3ff4332
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 430659477
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbc32f3f43fd0ccbc3df0040c130f0030f0c0cf0f0f0cfd
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 4462659217
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd30f7c3dc3f7c010304cf000c0c30f3c30c1
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3efcc8c3ef00c332cccbffdcff4ffdc0c8f32
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 17262659217
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fcc3ef0c8332f0fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 23662659217
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccfef0f80fef3f833233f43fd030403033c3c01f0f4c3e
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 750659217
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cc332f3f43fd30f80c1f0f4cf000c3c30f004cfd
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 878659217
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc330cc83fdf0c8c3e33f40c1f0f4cf000c3c30f007cfd
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 942659217
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cc3fd0cc8c3e0307c3d00c0cf0f004cfd
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 1070659277
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f70c1f0040c1f0f70cc3333cf000c0cf00333ccc
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc3e00fb03ef0fb3323ccbffdcff4ffd0ccbf32
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 1070659477
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cc33233f43fd30fbc010304cfc00c0cf0f3f3c3d
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 5038659217
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfdc307c010304cf000c0c30f3c0c3d
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03ccfe30fbc3ef3fb3323ccb0323ff7ffd0ccbf32
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 15278659217
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfef0cfc3e0cc8c3e33fbcfdf0f4cfdf004030f0c0cf003043fd
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 17838659217
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c0100c3c3033c00c1
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfef0cfc3ef0c833230f8cfe
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 5102659217
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff40c1c307cf000c0cf0f007c3d
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf30cfc33c33f03e30fbf32ccc8f3200fbc3e
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 17902659217
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3e0cc8c3ef0cfc3d33f7c0100c0cf003043fd
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 24302659217
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fcffef0f83fefff833233f43fd030403033c3c01f0f4c3e
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 1333059297
noncomputable def c1775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0040c1c3070cc3333cf000c0cf00333ccc
noncomputable def c1775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00ffcc8c3ef0f8332ccc8ffd0ff73fdfff4f32
noncomputable def c1775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1775tl c1775tr
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1775t⟩
theorem c1775tl_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tl.values = true := by
  decide +kernel
theorem c1775tr_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775tr.values = true := by
  decide +kernel
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1775tl c1775tr (by decide +kernel) c1775tl_closed c1775tr_closed
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 3893059297
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdf0f40fdc307c010304c3d33300ccc330cf000c0c30f3c3ccc
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f30f8f32fccbc3e0ccbffd00cb3fdf3f43fd3ff7332
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 14133059297
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f40fdc307c010304c3d33300ccc330cf000c0c30f3c3ccc
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f30f8f32fccbc3e0cc8ffdfff43fd33f7cfdcff7332
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 16693059297
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f40c1f333c01c3040ccc330cf000c3c30f3c0ccc
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcc3e3ccbf32f0f8c320cc8ffd0ff73fdfff7332
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 1333059397
noncomputable def c1779tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe49adba0003ba6b6e80028024d70017a01d35c005e8b74d70000b809382405d2074e0900038003690000000006000002f53180000fa98da40174add3824
noncomputable def c1779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17481d34ad05d2b74d2b40004c6db9d000135b6e7417480934ad05d2bd4d23529c80007110000000c8040006a6320105d20001234000006db9d
noncomputable def c1779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3200958595585) c1779tll c1779tlr
noncomputable def c1779trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e94cd7accd000049af546e948004ccdba52003b336e94cd6eccd4a720001ce529c926b739002fa98d2d400b926b4b5002ee9ad2d529cba6b739
noncomputable def c1779trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbba70a27000049c297c0004d7a9deba52003a79ae94cd6e9e600013190e080004d7a3824a7249adda529cba6b76900000190e0817480049a6
noncomputable def c1779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3148266833) c1779trl c1779trr
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087021237) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4d7a5ea6b74c0e980939adc0039d35926b0009a98c0018000), (unpackWindows 4 3 5 0x2e0ba6e948000), c1779t⟩
theorem c1779tll_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tll.values = true := by
  decide +kernel
theorem c1779tlr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tlr.values = true := by
  decide +kernel
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3200958595585) c1779tll c1779tlr (by decide +kernel) c1779tll_closed c1779tlr_closed
theorem c1779trl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779trl.values = true := by
  decide +kernel
theorem c1779trr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779trr.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3148266833) c1779trl c1779trr (by decide +kernel) c1779trl_closed c1779trr_closed
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087021237) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 2613059397
noncomputable def c1780t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e00c3c30fd00ff40332fc00400c1000c030f00c330f03d
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1780t⟩
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 2) c1780t.values = true := by
  decide +kernel
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 7733059397
noncomputable def c1781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cf03e3f0f803fd3f0f430fd00cc800c1ff007f3010c3300030030c030f0fc004f03d
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1781t⟩
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 2) c1781t.values = true := by
  decide +kernel
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 14133059397
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e00cfc30fd00ff40332fc00400c1000c030f00c330f03d
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 2) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part135
