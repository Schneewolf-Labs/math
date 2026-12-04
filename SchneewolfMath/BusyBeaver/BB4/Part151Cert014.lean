import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c1480M : Machine 4 := unpackMachine4 3137516677
noncomputable def c1480tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc330f00f3c33cf0cccc33f30000c33030cf0c030f0
noncomputable def c1480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf31330c4033130cc43c3c0ffc33ff00c0f0c031
noncomputable def c1480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1480tll c1480tlr
noncomputable def c1480trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0203f34cfcd3c00803cd003c4c0cd33334c3cd
noncomputable def c1480trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f0fc0c300f0303c33033fc0800030300c0f03
noncomputable def c1480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c1480trl c1480trr
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1480t⟩
theorem c1480tll_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tll.values = true := by
  decide +kernel
theorem c1480tlr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tlr.values = true := by
  decide +kernel
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1480tll c1480tlr (by decide +kernel) c1480tll_closed c1480tlr_closed
theorem c1480trl_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480trl.values = true := by
  decide +kernel
theorem c1480trr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480trr.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c1480trl c1480trr (by decide +kernel) c1480trl_closed c1480trr_closed
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 3329516677
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3c00c0c3030f3031
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ff33303f333c337c020cccf33
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 3393516677
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c3c40cdc33703100c0c3030f00f1
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3cf33f308333ccccc0f
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 3457516677
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030f00f1
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf3303ff330ccf3333ccccf3
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 3649516677
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c0cd003c4c0f1033c4333ccccf0303c000c33030cc0f0c031
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f33330c03f300f3f308033333334f0023c3083333
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 3777516677
noncomputable def c1485tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c1485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc34cf31003c4cc310c0f03c3c300c4c331
noncomputable def c1485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1485tll c1485tlr
noncomputable def c1485trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc08fc023cc08cfcd30334cccd30f34f002
noncomputable def c1485trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c300f0f03c03f30cccc3f33003cc0ff3
noncomputable def c1485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c1485trl c1485trr
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1485t⟩
theorem c1485tll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tll.values = true := by
  decide +kernel
theorem c1485tlr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlr.values = true := by
  decide +kernel
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1485tll c1485tlr (by decide +kernel) c1485tll_closed c1485tlr_closed
theorem c1485trl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trl.values = true := by
  decide +kernel
theorem c1485trr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trr.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c1485trl c1485trr (by decide +kernel) c1485trl_closed c1485trr_closed
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 2574372677
noncomputable def c1486tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba6401bf2a0002bf2f48c2a6401bf2a00003f2f180000000006024a280001802b2a0000600002800048c
noncomputable def c1486tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca06e9b80714e44c940000a06e9b806f4e4ba6401c72a0002806fcb02a6e01bd390a9b80714e4
noncomputable def c1486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728265858216) c1486tll c1486tlr
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a6401bd59ee99000050f000a001989c0548df993e01520000c09374800393e4dd2000e5193748e39bc94dd237e6f240548e39bc94c94000e2f53250003795000037e5e540560000a99015237e6f2405600037d5
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106836609) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6fc80717e5e01bc0018000), (unpackWindows 10 3 5 0x2e9b9537ba6454c8056264a4dd202a40028000), c1486t⟩
theorem c1486tll_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tll.values = true := by
  decide +kernel
theorem c1486tlr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tlr.values = true := by
  decide +kernel
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728265858216) c1486tll c1486tlr (by decide +kernel) c1486tll_closed c1486tlr_closed
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106836609) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 2606372677
noncomputable def c1487tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f033fc03fc0fff0fffc033f03cfc0f0f0000c33030fc3c3f3f0
noncomputable def c1487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fdf0ff40ff1f00f4c0fd300c7c0310fff0fffcffff000f1
noncomputable def c1487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1487tll c1487tlr
noncomputable def c1487trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe3cffbfffd3c008f0fef3ff43ffd3cff7f3fd03ff4fffd
noncomputable def c1487trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff0cf3cf3ff3cf0c03ff00f0fff8fffeffff8f0cf
noncomputable def c1487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1487trl c1487trr
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1487t⟩
theorem c1487tll_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tll.values = true := by
  decide +kernel
theorem c1487tlr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tlr.values = true := by
  decide +kernel
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1487tll c1487tlr (by decide +kernel) c1487tll_closed c1487tlr_closed
theorem c1487trl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trl.values = true := by
  decide +kernel
theorem c1487trr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trr.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1487trl c1487trr (by decide +kernel) c1487trl_closed c1487trr_closed
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 2564788677
noncomputable def c1488tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0310c3f330fc300c4303c000c3c030cc0c3f03c
noncomputable def c1488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fd30fc7c3f1303f403f1c03c4f0f1fc3c703f1
noncomputable def c1488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1488tll c1488tlr
noncomputable def c1488trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f3c038300fcc03cf3c2fc00833c2ccf0bf3c2
noncomputable def c1488trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3f3f0f3fc3fcf0f03c3f0f0f33c3c3f0f
noncomputable def c1488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1488trl c1488trr
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1488t⟩
theorem c1488tll_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tll.values = true := by
  decide +kernel
theorem c1488tlr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tlr.values = true := by
  decide +kernel
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1488tll c1488tlr (by decide +kernel) c1488tll_closed c1488tlr_closed
theorem c1488trl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488trl.values = true := by
  decide +kernel
theorem c1488trr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488trr.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1488trl c1488trr (by decide +kernel) c1488trl_closed c1488trr_closed
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 2567988677
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f1303f403f1003c700f1c0fc730fc300c4303c000c330300c3f3c031
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fcfc3ccf0f03c3f0f0ff3c3cf00e0c03f33c23c00833c23cf0b300f
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 2580788677
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f03c3c33c2303f4f0023c038c031003c4303c000c330300c3f003f1
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 2590388677
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f03c3c33c2303f4f0023c038c031003c4303c000c330300c3f003f1
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 2596788677
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1303f7f0fc300c400f10c0f030fc000c33030fc0c0f0fc
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cf3fefcff8300f3c0fbf03efc3f4f0020cf0833fe
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 2599988677
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f7f031003c403f10c0f030fc000c33030fc0c0c031
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3cffbf3fe0c03cf03efc3f4f0020cf0833fe
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 2603188677
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f7c0fdc0fc700f100fc4c3f1f00c730fc300c4303c000c330300c3f000f1
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f3f0f33c3c0f0fc3c3fcf0fcc03cf03e0c03f33c2fc00833c23cf08f00f
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 2612788677
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f03c3c33c2303f4f0023c0f8c031003c4303c000c330300c3f003f1
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 2615988677
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f430fd003c403f103fc433fc0fff0303c000c330300c3f0c031
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f03c3cf3fe03ff8fffe3c0f8f0fe0fff4f0020cf0803fe
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 2622388677
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f400f100fc430fc000c330300c0f0c031
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c030f03c3cf03e3c00830c20cf08300f
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 2817596677
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f100f40fd00c703100c0c3030f00f1
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf003cc0f033f3c3030f0c30f0cfc3
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 3457596677
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b03d03f70fdc0c40f100c0c3030f30f1
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333cff3f3cc3f3cfcfff3
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 3969492677
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd033c4ccf1003c7333c300c4c0f1cc0f333300c0f00330000c330300ccc0333c
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330fcc03c330fccc0f30030cc0c300f3f308f0c233308f00233334c002303083003
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 3969508677
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf130334c03100cc40f310cfc03ff0000c330300c3c0303c
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c30030300c300f00c08330203f34c0023c0080f02
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 3969516677
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcc0cf03300f002f00830303340f1c3c4c3c00c0c30c0c70cd
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 3969596677
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcf0cfc3300f002f0083c303f40f1c3c4c3c00c0c30c0c70fd
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 4225444677
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff008003300c002c008c3c00c003c03c4c02
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 4289492677
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02300c00d00c0c3c03c7002
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 4289508677
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c0080f100340cd30f0f3c00c0c303cc0031
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cc033c0cc0fc30bcc20c0b302fc08003
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 4289580677
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02300c03d00c0c3c03c7002
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 4289588677
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00b30200f40fdc008f3c00c4f3000c0c3030f00f1
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cc030c0cf030f0b3c2030b0c2f30bfc2
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 4289596677
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f300f002f0080c300f433103c4ff000c0cf030f03fd
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 4372644677
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e300f00200c0c3c03c7c02
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 4404644677
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0ff00803ef0f80f10fc4c3c00c00f033f3002
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 4407844677
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e300f00200c0c3c03c7c02
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 4545492677
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0083cd3f340f10cf0f3c3337ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c333ff08c333ccf3c2f3083c2c30b302fc080c23308fc2
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 4609492677
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337002f3c40f133c4ccdfcf033c3cf0c3c00c3c30f0f3c31
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03ff33303c30f0cccc33f0cccc2030b0c2f308f33
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 4609516677
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00bc02f3c4ccdf337c3103c4c3c00c3c30f0f0cf1
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f0cccf33c308c33f0cff33
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 4868644677
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133f3cfc03c7c3c00c303030f00fc
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fc0ec00bc023038c33
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 4875044677
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c0e30cc0f100c0c3c03f3002
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 4884644677
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x233f00f10fc4c3c00c00f000f00fc
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc33003fc0e300bc023038033
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 4891044677
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c03330ccc0ef00800ef03800203c43f103f003003c0c3c33f3002
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 4894244677
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc33003fc0ef008c0e00cc00203c43f103f003003c0c3c33f3002
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 4907044677
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c3e30cc0f100c0c3c03f3002
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 4910244677
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30ccc3ef0fbc33c00bcfc03c40fc00c0c3c33f3c02
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 4916644677
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c3e30cc0f100c0c3c03f3002
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 4923044677
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0b0c2f30b302c00bc02fc080f133f0ffc3cf003003c0c3c03f03f1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303cc333ffbffe0ccfcfe03f8cfe3cfbfc230fbc3efcf83fe
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 4926244677
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8c3ef0f803ec00bc02c0f80f10ff0ffc03f00300fc0c3c33f03f1
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cc0f0fccff3033c0f3fff8c33cff8cfef3f83fe3ff8cf3
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 4929492677
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303fcc2fc0b0c230cfc0203370023cf00300cc0c3c03c7302
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 4929508677
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0b002f0080f100c0c3c3cf00cd
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303c033fc0b0c2f308c33
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 4929516677
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303cc33c30bcc20ccf302c00bc0203c403030f0f3c0337f02
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 4929588677
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f02c00bc02cc080f100c0c3c3cf00fd
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0cccf33303ffc2f3083c2cf08c33
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 5012644677
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf33303c0cec30bcc230cf302c00bc023cf00300cc0c3c03c7f02
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 5028644677
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe30cf00200c0c3c03c7c02
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 5044644677
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ffff8c3303fbc02f0fbcfe0fc4ffc03c4c3c00c03f033f3002
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 5076644677
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0038c33303f00200c0c3c03c7c02
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 5108644677
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f033fc3ef00803e30cc0f10fc4c3c00c00f033f3002
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 5111844677
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c33303f00200c0c3c03c7c02
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 5249492677
noncomputable def c1536tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f0333cf0cc0303c3c0f00330c0cc3c030000c0c0300c0c0c330
noncomputable def c1536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1c33c730f13c3c7f0f1003c700f13ccf3f33cc00c430f1
noncomputable def c1536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1536tll c1536tlr
noncomputable def c1536trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30bf0c2c0334f002fc00bfcf1c00373cf1f33c43cf13f3c400cd
noncomputable def c1536trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3ff00f0cc3f330f0c03f300ff000cc0c3f030cf00f
noncomputable def c1536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c1536trl c1536trr
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1536t⟩
theorem c1536tll_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tll.values = true := by
  decide +kernel
theorem c1536tlr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tlr.values = true := by
  decide +kernel
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1536tll c1536tlr (by decide +kernel) c1536tll_closed c1536tlr_closed
theorem c1536trl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536trl.values = true := by
  decide +kernel
theorem c1536trr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536trr.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c1536trl c1536trr (by decide +kernel) c1536trl_closed c1536trr_closed
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 5249516677
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cc0f0c0fc02c00f30303340f1c3c4c3c00c0c3000c70cd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 5249596677
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0cc0f0f0fc02c00f3c303f40f1c3c4c3c00c0c3000c70fd
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 5505492677
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f0c3303f003fc0bcc2cc0c0cd3cf00f13cc003030c033030f3c02
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 5505508677
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f10334c3c00c0c303cc0f3c
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f0c3303f003fc0bcc2000f303
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 5505516677
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f0c3303c303f30b003cc0fc0203c40cd30f003030c0f303cf3f02
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 5505588677
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0203c40fdf008c3c00c0c303cc0f3c
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30f3c3303c3030f0bfc2c00f303
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 5505596677
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023cf00f103f4f3000c0c300cc0c3c
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0f0f3c3303f303f30bfc2c00f0c3
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 5569492677
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334f3103c4c310cf0f3c0cc7ff0f3c0ff0fcc0030f0c033033c0c3c
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cc0f0c3c3c3030f0c3cf0f0033f0bfc23308fcdf00bf02f30b303
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 5633444677
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00c00f0008c0200c0c3c03c7c02
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 5825492677
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0cd0ccf3333c003c733300c0f00330000c330300ccc3303c
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3cccf30c03f300f3f308c03333334f0023c308c0f3
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 5825508677
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303340ccd0ffc0303c003c430f00f3c03330000c330300fcc033f0
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0303c0c3300ccc0f330cc080f0203f34f00200c08c033
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 5889492677
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1303733c30c40f1c0f0c3c00c3c3000f033c
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3c00fc03cc0f00cf033300bc0233080f3
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 5889516677
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f13034c3100c3c3030f00f1
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cc0f0c3c00f00cf03303cf00f
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 5889596677
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf033c3cf003c033c0ccc0f33f40f1c3c4c3c00c3c3030c7c02
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 6145460677
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc0f03343cdf00803103c4cf000c0c3030f000d
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 6145492677
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023cf00f10f34ff000c033033c0c3c
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303f333f30bfc2c0cf0f3
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 6145500677
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3cdf00b03330f033100c0cf03fc00f1
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 6145540677
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c7cf000c3c3033c0c3c
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033303fffdf3f43fd3ff7c02
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 6273444677
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c23f080c2330bcc203c7c0200c0c3c3cf3f02
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f3f3303c30f03cf0f3c0cc333cccc3f3
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 7681444677
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02003c0f100c003c30f0c02
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 9025468677
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 9153468677
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 9217468677
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 9345468677
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 9473468677
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 9537468677
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 9857468677
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cfc0200cfc330008c0df0340f100c0c3c0037002
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 10049468677
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0200cc00d00c0c3c03c4002
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 10113468677
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0cccc0ff30bf020308033f00800d0008f3c00c0c3c03c4302
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 10177468677
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03303cc3f3003400200c0c3c03c7c02
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 9473476677
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 10113476677
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c033030bcc20ccc00df008f3c00c0c3c03c7f02
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 8961492677
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf008c0f03c403030f000d
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 9025508677
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 9089508677
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10034f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ffc2000cc0f0c0bf020f34002f00bcc2
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 9153508677
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 9217508677
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 9345508677
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 9409508677
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4c3c00c0c303cc0f3c
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c003303ff02000bc020c0bcc2
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 9473508677
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 9537508677
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 9665508677
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c033303ff02f008302f3080cd03c400d30f003030c0f303cf0002
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 9793508677
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x80f100340cd30f0f3c00c0c303cc0031
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00cc00f303ff02f0083023c0bcc2
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 9857508677
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0330c03c00330c0ccf033000340002000c0303c003c4f002
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 2) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 10049508677
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0200cc00d00c0c3c03c4002
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 10113508677
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f00cc0c2f308333f00800d0008f3c00c0c3c03c7f02
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 10177508677
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03303cc3f3003400200c0c3c03c7c02
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 9025516677
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff00800303c403030f000d
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 9089516677
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303303c0cdf00800300c40f100c0c3030f000d
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 9345516677
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff00800303c403030f000d
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 9473516677
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc02000c00d00c0c3c03c4002
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 9729516677
noncomputable def c1588tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f0f3300c0f0f03c0f0c0fc30000c030303c0c03330
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03430f10f3c4000d030c43c313ccf000310c0c400f1
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c1588tll c1588tlr
noncomputable def c1588trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc08fc02ff008f3020f334f0020033430cd03337f002
noncomputable def c1588trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3c3c0f3f03c030f0003c300fff308003300cccf00f
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1588t⟩
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tll.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlr.values = true := by
  decide +kernel
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trl.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trr.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 10049516677
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff00803303c403030f000d
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 10113516677
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c033030bcc20ccc00df008f3c00c0c3c03c7f02
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 8961580677
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf008c0f03c403030f003d
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 9089588677
noncomputable def c1592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0c20c0c03d00c0c3c03c7c02
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  decide +kernel
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 9153588677
noncomputable def c1593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0c20c0c03d00c0c3c03c7c02
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  decide +kernel
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 9217588677
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f433103c403d3fc0c3c00c0c3033c0031
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f303c0cf0c0c0c3f0080c20f083c3
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 9345588677
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f030bcc20c0c03df008f3c00c0c3c03c7f02
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 9409588677
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00c40f100f4c3c00c0c303cc0f3c
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c303303c3c2fc080c2f30bfc2
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 9473588677
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f000c0c2f308303f00803d0008f3c00c0c3c03c7f02
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 9537588677
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c003030bcc20c0c03df008f3c00c0c3c03c7f02
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 9665588677
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccc0ff0080c20f080f100f4ff000c0cf030f03fd
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 9793588677
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0080f100f40fd30f0f3c00c0c303cc0031
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c333303c30f0f08fc20308cc2f30bfc2
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 10049588677
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f030bcc20ccc03df008f3c00c0c3c03c7f02
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 10113588677
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f030bcc20ccc03df008f3c00c0c3c03c7f02
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 10177588677
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0fccc0f0ccfcc2ff080f3fc0803df008f3c00c0c3c03c40c2
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 9345596677
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ffc0bcc2030c0f100f4c3c00c03303cf3c02
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 9473596677
noncomputable def c1605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f000ff02f3080c3f00803d0008f3c00c0c3c03c4302
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1605t⟩
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  decide +kernel
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 9665596677
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0ff0080f303c403030f003d
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 10113596677
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f03ccc0fff0bcc20f08333fc0803df008f3c00c0c3c03c40c2
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 10244644677
noncomputable def c1608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x38c0f03c403030f3c02
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  decide +kernel
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 10247860677
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0cdf00800e00c40f100c0c3030f000d
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 10247868677
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0337c02003803100c0c3030f00f1
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 10247892677
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf00313cc0cf000c0c300cc0ff0
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fff0800e303ff0203343cdf00bcc2
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 10247900677
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe303c3cd03c40cdf008c3c00c4cf000c0c303fc0331
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 10247932677
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7c02003803100c0c3030f00f1
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 10247940677
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c70f130f003100c0c30f0c3031
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc0ef038c0ff00800ec3f4cfdf3f700e
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 10247948677
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038c0f003b0fdf00b00ec3c703103c4c3c00c0c3000c40fd
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 10247956677
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7c02003803100c0c3030f00f1
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 10247972677
noncomputable def c1617tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0ff0ffc0c3cf3c03f000c0c3033c33f0
noncomputable def c1617tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c7ffc0ff33fc3ff0031
noncomputable def c1617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1617tll c1617tlr
noncomputable def c1617trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b3fd3ff7ffd03f70fd3fc7ff1c0f43fd
noncomputable def c1617trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3f3bfce303cccec038c0ef03bcce
noncomputable def c1617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1617trl c1617trr
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1617t⟩
theorem c1617tll_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tll.values = true := by
  decide +kernel
theorem c1617tlr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tlr.values = true := by
  decide +kernel
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1617tll c1617tlr (by decide +kernel) c1617tll_closed c1617tlr_closed
theorem c1617trl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617trl.values = true := by
  decide +kernel
theorem c1617trr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617trr.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1617trl c1617trr (by decide +kernel) c1617trl_closed c1617trr_closed
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 10247980677
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc703103c70f133f3cfc00c0c3030f0031
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc0ef038c0ff00800effc40fdc3f700e
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 10635044677
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e000c00200c0c3c03c7c02
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 11275044677
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2f3f00f10fc40fc00c00f030f0cfc
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30cfc33303fc0ef00800e3038033
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 11339044677
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e00cc00200c0c3c03c7c02
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 10638244677
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003800303c403030f3c02
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 11342244677
noncomputable def c1623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003803303c403030f3c02
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  decide +kernel
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 10260644677
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x38c0f03c403030f3c02
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 10263860677
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0cdf00800e00c40f100c0c3030f000d
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 10263868677
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0337c02003803100c0c3030f00f1
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 10263892677
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0038c0ffc080cdf00bcc200c4c3c3cf033000c0c303cc00f1
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 10263900677
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe303c3cd03c40cdf008c3c00c4cf000c0c303fc0331
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 10263932677
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7c02003803100c0c3030f00f1
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 10263940677
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7c3103c403d30f003100c0c30f0c0c31
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc0e303fc0203f4cfdf3f400e
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 10263956677
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f7c02003803100c0c3030f00f1
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 10263972677
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0fc403d00c4cfc3ff00f13cf03f030f0f3000c0c3003c00fc
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0ff338f0efc3bfce303bfc2003bf0203f7c02f30bc0e
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 10263980677
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e303fc0230f40fd003803103c4c3c00c0c3033f03f1
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 10651044677
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e000c00200c0c3c03c7c02
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 11291044677
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33303cc0ef00800ef0380f10fc4c3c00c00f033f0002
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 11355044677
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e00cc00200c0c3c03c7c02
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 10654244677
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003800303c403030f3c02
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 11294244677
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33303fc02003bc0e33f00f100c00f030f03f1
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 11358244677
noncomputable def c1639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003803303c403030f3c02
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1639t⟩
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  decide +kernel
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 10276660677
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0cdf00803e00c40f100c0c3030f000d
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 10276668677
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0200f80f100c0c3030f00cd
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 10276692677
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0ff30bc02fc0803e03c4c3c3cf033000c0c303cc00cd
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 10276700677
noncomputable def c1643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c0f03343cdf008c3c0cc4cf000c0c303fc00f1
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  decide +kernel
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 10276732677
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0200f80f100c0c3030f00fd
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 10276740677
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f130f4c3c00c0c30f0c3c31
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc3e303c03e33f7cfdf008c3e
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 10276748677
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30fbc0200fbc3e33f40f103f7c3000c0c3030f3cfd
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 10276756677
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0200f80f100c0c3030f00fd
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 10276772677
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffcf3f03fcfff0c3cf0f3c3000c0c300fc0cfc
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3f8ffefff8c3ef0fbc0233f7cfd00f8cfe
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 10276780677
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3ff3ffc03c7c3c33f3c3000c0c3030f3cfc
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0fbcfefffbc0200f8ffdf3f43fdfff4c3e
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 10279860677
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c4c3c00c0c30f0c0031
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03ec0f8ccdc0340cdc337c02
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 10279868677
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e303cccdf00803e30c40f100c3c3030f30f1
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 10279900677
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313cf3ff030f0031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ffc2fc0bcc200f83cd3f340cd03c430d3337c02
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 10279908677
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f133c7cf1f0f0c3100c3c3030f3c31
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3cfbf3e303fc3ef00803e30f833e
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 10279932677
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0f8c0f00fbcfdf008c3e03c4c31f0c4c3c00c3c30f0f0cfd
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 10279940677
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0f8c0f00fbcfdf008c3ef0f7c3103c4c3c00c3c3030c4cfd
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 10279948677
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30fbc0200fbc3e33f7c3103c4c3c00c3c3030c7cfd
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 10279956677
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30fbc0200fbc3e33f7c3103c4c3c00c3c3030c7cfd
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 10279972677
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c4ffcfff0c3133f3cfc00c3c3030f03fc
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3f8c0f00f8c3e33f7cfdf00bc3e
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 10279980677
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c43f133f0ffc00c3c3030f0c31
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc3ef3fbffef00803e0ff4ffdfff4c3e
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 10279988677
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0200f83fe30c40f100c3c3030f0cfd
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 10667044677
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e000c00f0008c0200c0c3c03c7c02
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 11307044677
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc3e00f8c3e00ccc020fc400233f003003c0c3c03c7c02
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 11371044677
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e00cc00f0008c0200c0c3c03c7c02
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 10670244677
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f00f8003300c0023008c3c00c003c03c7c02
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 11310244677
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30ccc3ef0fbc33f00bcfc03c40fc00c0c3c33f003e
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 10292644677
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0200fbc3e33f00f100c00f030f03f1
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 10295844677
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c0f03c403030f3c02
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 10427044677
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e0c0fc0200c0c3c03c40c2
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 10683044677
noncomputable def c1669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ff30803e0c0fc02fc08f3c00c0c3c03c40c2
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1669t⟩
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  decide +kernel
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 11067044677
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f08cf13fc7c02f3f3ffc00c0c3cf0f00f1
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cffefff833333fbcfe30fbc3e03f83fe
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 11323044677
noncomputable def c1671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30bcc20fc7c02fc08cfc3ff0c3c00c00f03cf00f1
noncomputable def c1671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3ffbffe0ccccfef3fbc3eff0803efcf83fe
noncomputable def c1671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1671tl c1671tr
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1671t⟩
theorem c1671tl_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tl.values = true := by
  decide +kernel
theorem c1671tr_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671tr.values = true := by
  decide +kernel
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1671tl c1671tr (by decide +kernel) c1671tl_closed c1671tr_closed
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 11387044677
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ff30803e0ccfc02fc08f3c00c0c3c03c40c2
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 10686244677
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ff30803e030c0f1f008c3c00c03303cf3f02
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 11006244677
noncomputable def c1674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f80f303c403030f3c02
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  decide +kernel
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 11326244677
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02f3080f10fc7c023cf0cfc00c03f030f0ffc
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c0f3303cf0ffcfbcfe00fbc3e0cfbffe
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 11390244677
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc083f1f008cfc00c0c3c3cf00f1
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3ff3e00fbc3e0cf80f3
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 11649492677
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf00313cc0cf000c0c300cc0ff0
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c003003cc0ffc0bcc203343cdf00bfc2
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 11649508677
noncomputable def c1678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c1678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c003003cc0ffc0bcc20f37c020c0bfc2
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tl.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678tr.values = true := by
  decide +kernel
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 11649516677
noncomputable def c1679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02000c30300c40f100c0c3030f00cd
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1679t⟩
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  decide +kernel
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 11649596677
noncomputable def c1680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02000c3c300c40f100c0c3030f00fd
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1680t⟩
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  decide +kernel
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 11905444677
noncomputable def c1681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f000c00f03c403030f3c02
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1681t⟩
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  decide +kernel
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 11969492677
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303fcc2f00bf02000c0f13cf00313cc003030c033030f00cd
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 11969508677
noncomputable def c1683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303fcc20c0bf02000c0cd00c40f130f003030c0f303cf3c02
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1683t⟩
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  decide +kernel
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 11969588677
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0200c40f103f4c3c00c0c303cc0f3c
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303c003f3083c2ff08303
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 12033444677
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003003c00200c0c3c03c7c02
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 12225492677
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0ff30bc02fc0803303c4c3c3cf033000c0c303cc00cd
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 12225508677
noncomputable def c1687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f003cc0ff308302fc080330334f3c03c4f3000c0c3030f3c02
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1687t⟩
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  decide +kernel
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 12225588677
noncomputable def c1688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f00cfc020f0833303f4c3c03c4cf000c0c303fc03fd
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  decide +kernel
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 12289492677
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccd3cf0c313cc7ff030f3f3000c3c30f3c033c
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f3c3c033003cc0ff308fc2f00bf02330bfc2
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 12289516677
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c30c4f31f3c3ff000c3c30fcc0c3c
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c00f303c30ff30bfc23f37c02fc08033
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 12548644677
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303fc0e0fc7c0200cccf133f00f130f0030c0c00f0f0f3cf1
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 12555044677
noncomputable def c1692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002f3f00f10fc40fc00c00f030f0cfc
noncomputable def c1692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc33303bc0e00cfc33
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1692t⟩
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  decide +kernel
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 12564644677
noncomputable def c1693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02f03803333f00f100c00f030f03f1
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  decide +kernel
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 12571044677
noncomputable def c1694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff03800e303803300080f10fc4c3c00c00f033f3c02
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1694t⟩
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  decide +kernel
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 12574244677
noncomputable def c1695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02f03803333f00f100c00f030f03f1
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  decide +kernel
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 12587044677
noncomputable def c1696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff0f8033003c0f10fc4c3c00c00f033f3c02
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1696t⟩
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  decide +kernel
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 12590244677
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cfc3e00cc00f0fc7cfc03c4c3c00c00f033f3c02
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 12596644677
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc02f0f803333f00f100c00f030f03f1
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 12603044677
noncomputable def c1699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3083c20fc7c02fc08cfc3ff0c3c00c00f03cf00f1
noncomputable def c1699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f00cc333003c3fe3ff8cfef0fbf3ef3fbffe
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tl.values = true := by
  decide +kernel
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699tr.values = true := by
  decide +kernel
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 12606244677
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0203c43f1f008f3c00c00f030f0cfc
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f3c3c00ff0fbf3e00ccc0f
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 12609444677
noncomputable def c1701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00cc00f03c403030f3c02
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  decide +kernel
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 12673444677
noncomputable def c1702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c333f308033003fc02fc08f3c00c0c3c03c40c2
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  decide +kernel
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 14081492677
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf00f1ffc0c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfcfc2ff08c3ffc08cc20f34fcdf00bcc2
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 14084708677
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf133f3cfc03c70f030f3c3000c303003c3c3c
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc30e3c3bf0ef337c023fc7ff13337c0e
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 14087908677
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc020c380f100c3c3030f0ccd
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
