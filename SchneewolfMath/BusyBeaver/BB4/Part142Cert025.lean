import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1502M : Machine 4 := unpackMachine4 2121443457
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f01000700100c003c0cf0c01
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c30e3c380f33cc800e00c8c320cc8c0e
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 2121443477
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30730103040fc00c003c0cf3001
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0f3033cc0e0cc8f3233c8f0e
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 2121443497
noncomputable def c1504tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c1f000400c1c0307033c000c0c03c00cf0c33c
noncomputable def c1504tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03b33323ccc8c3323c0c80332c0cc83332
noncomputable def c1504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c1504tll c1504tlr
noncomputable def c1504trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333cc0cf3c33cc30f3ccc38f30ecc0cf30f3
noncomputable def c1504trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33ccccf0f33c0ccfcf3cc30cfcc33f0ccf
noncomputable def c1504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c1504trl c1504trr
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c1504t⟩
theorem c1504tll_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tll.values = true := by
  decide +kernel
theorem c1504tlr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tlr.values = true := by
  decide +kernel
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c1504tll c1504tlr (by decide +kernel) c1504tll_closed c1504tlr_closed
theorem c1504trl_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504trl.values = true := by
  decide +kernel
theorem c1504trr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504trr.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c1504trl c1504trr (by decide +kernel) c1504trl_closed c1504trr_closed
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 2121443537
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307301030433c00c00f000f3001
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf32cf04c320cc8c0e
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 2121443557
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30383323cc8f0ec307301030433c00c003cc004c32
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 2121443597
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30383323cc8f0ec307301030433c00c003cc004c32
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 3401451217
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cc040c1c3043f000c033003c3001
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e03cc332003430d30c8f32
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 3401491217
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30383323cc8f0e0c370c1003730100c30010304c32
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 3401571217
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f0730100c00f0c0040c1
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccf320cf4c320cc8c0e
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 4681443217
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80c1c30430100c0001c007301
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0e03ccc0e0cc8f32003830e
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 5961443217
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf230c83323cc80c100c3001cc070c1
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c30f033c0f33c380330ccc00f
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 8521443217
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc0e0cc8f323c380c1c30700100c0330cc04c32
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 9801443217
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf30383323cc8f0e00c80c1c30430100c3001cc04c32
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 11081443217
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0cf3cc8c0e3c3b0c130cb30100c30010304332
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 12361443217
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb3c130c80c100c3001cc070c1
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0f3033cf0e33c8ff23038333
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 14921443237
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304f0cc007301c3c33f000c3030ccc0c0c
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fcc0e0c38f0e30c83320f073c13f04f32
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 14921443257
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30383323cc8f0ec3073010304f0c00c0c0cc004c32
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 14921443297
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303200cc800c13030430320cc33330c000c0300ccc030c001
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333fc00ff303fc0cff300ccc0f3ccccb300e0cc380cf3
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 14921443337
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3c380f33cc8c320cc8c0e0307001cc04c0c00c000c3c330c1
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 14921443377
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c10c07301030400100c0c0c3c33001
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03cc00e30c83323cc8c0e
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 14921443457
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307301fc0700100c0c3c3cf3c01
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03ccf32f304c320cc8c0e
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 14921443477
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccb0c1cc040c130cbf3cf3f3c3c00c0c3c3cf3001
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03fccfff3fcf0efc38c0efccbcf2f0380f3
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 14921443497
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8c0c13c0cbf0320ccf3c001000c0f03cfc0f000c1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0c3fcf0fffc3fcf0f3fc038330efc0cc0cf3
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 14921443537
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c0073010304f3c00c03f030f00fc
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf0e03ccf32cf04c320cc8c0e
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 14921443597
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30383323cc8f0ec3073010304f3c00c0c3cc004c32
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 16201451217
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f0730103070c1c3c33f000c3030ccc3001
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fcc0e0c38f0e30c83323f04c0d3c34f32
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 17481443217
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff3cc8c0e3c3b0c130cb30100c30010304332
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 18761443217
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf038f0ef3c8f32fcc8c0ef0cb0c130cb30100c30010304332
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfffcfc0fff3fcc3ff0fc0f3f0cff33f3ccf3f
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 21321443217
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3c380f33cc8c320cc8c0e0f040c1c30700100c03f0cc073c1
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 22601443217
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff30383323cc8f0ecf070c10f0730100c30010304c32
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 23881491217
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc340cdc3073c1c037001cc0433000c0c303cc00c1
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff3338fce03cc3f23038332cf34c323cc8f0e
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 23881571217
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333dc3f73c1c3043c1c0f7001cc043f000c0cf03fc00c1
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff3338fce03cc3f23038332cff4c323cc8f0e
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 25161451217
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f04c00d30304ccc130f0703f0c3fc300f0000c30030c33c000c1
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3033fc30ce0f3380cf30fcc8330e33c3403320ccc83f0e
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 2) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 25161491217
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d03070c1c03700100c0c300cc3301
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33380f30fccc0e30c83323cc8f0e
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 25161571217
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f733dc3043c1cf07001cc043f000c0cf03fc00c1
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff3338fce03ccf323038c320ff73fd0cc8f0e
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 2127843257
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3b300e0cc3bc332c0cc8c3320c03b3032000cb0032003040030c00300001c03040332
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033ffcf33033f3cf3f33cc3cf33f3cf0cf3f03cc0cf3c03cff30e300cc00f3303ccccf3
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 2127843337
noncomputable def c1538tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30430c1cc304f0c1c003000c1000c0c030f00c300c1
noncomputable def c1538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30ecc038030ec0c3bc33200ccb033230cc8300e
noncomputable def c1538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1538tll c1538tlr
noncomputable def c1538trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3003cf00f3303cff30e0cc3b330e3cc38c033
noncomputable def c1538trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf3f3cffcf33033c3cf3c33ccccf3f33cf3cf3
noncomputable def c1538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1538trl c1538trr
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1538t⟩
theorem c1538tll_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tll.values = true := by
  decide +kernel
theorem c1538tlr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tlr.values = true := by
  decide +kernel
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1538tll c1538tlr (by decide +kernel) c1538tll_closed c1538tlr_closed
theorem c1538trl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trl.values = true := by
  decide +kernel
theorem c1538trr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trr.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1538trl c1538trr (by decide +kernel) c1538trl_closed c1538trr_closed
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 2127843457
noncomputable def c1539tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cb00c10c0c83001000c0003cc00f000c1
noncomputable def c1539tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3b300e0cc38000ec0cc8c332f0ccb000e
noncomputable def c1539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1539tll c1539tlr
noncomputable def c1539trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333cc0cf3c33ccc0f3fcc380033300cfc0f3
noncomputable def c1539trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033f00cf3033ffcf30f3cf3cf33f3cc00cf
noncomputable def c1539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1539trl c1539trr
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1539t⟩
theorem c1539tll_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tll.values = true := by
  decide +kernel
theorem c1539tlr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tlr.values = true := by
  decide +kernel
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1539tll c1539tlr (by decide +kernel) c1539tll_closed c1539tlr_closed
theorem c1539trl_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539trl.values = true := by
  decide +kernel
theorem c1539trr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539trr.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1539trl c1539trr (by decide +kernel) c1539trl_closed c1539trr_closed
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 2127843537
noncomputable def c1540tllll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x2547000cf8136400001c8137d64d90001a7000038136425469c0000e04d91444a3038137cf580000000000000c01a44a3000000030051129c0000004c71444a30f8137cf58
noncomputable def c1540tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x951c7cf3e04d90001a70f3cf8136425469c3cf3e04d90951a7033cf8136425469c0033e04d9002547033cf8136400069c0cf3e04d90025470f3cf81364
noncomputable def c1540tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 465093636133732) c1540tllll c1540tlllr
noncomputable def c1540tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x2546833e04df7000951a0038137dc000095033e04df7000001a0cf8137dc000000137d64df7025469c7cf3e04d9002547137cf8136425444a0000137dc000006800e04df70
noncomputable def c1540tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x51128c0033cf3e01444a3000033cf8069128c0000cf3e01444a3000000cf8000001a3cf8137dc0025468f3e04df700002547cf8137dc1a44a3000000cf80
noncomputable def c1540tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 163892697554800) c1540tllrl c1540tllrr
noncomputable def c1540tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 465227585426276) c1540tlll c1540tllr
noncomputable def c1540tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1444a3204df3cf8069128c7cf3cf3e01444a3137cf3cf8069128c4df3cf3e01a44a30f3cf3cf8051128c0cf3cf3e01a44a3033cf3cf8051128c3cf3cf3e01444a31f3cf3cf80
noncomputable def c1540tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x51a44a0000cf80c495112800033e03101a44a0000cf80c406912800000e0310000000000031004000001f5937c4010095110004df58a546912800000e031
noncomputable def c1540tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1892817102544555904) c1540tlrll c1540tlrlr
noncomputable def c1540tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x51a44a3cf3cf80c4951128f3cf3e03101a44a3cf3cf80c406912833cf3e03101a44a0033cf80c546912800cf3e03125444a0cf3cf80c546912833cf3e031
noncomputable def c1540tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0xe04df59a495112a04df3e0310000093e04df594406912937cf3e03101a44a7cf3cf80c5469129f3cf3e03125444a4df3cf80c546912937cf3e031
noncomputable def c1540tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 671338294586630193) c1540tlrrl c1540tlrrr
noncomputable def c1540tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 671338160637337649) c1540tlrl c1540tlrr
noncomputable def c1540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1892816964015083392) c1540tll c1540tlr
noncomputable def c1540trlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x2564df1141e0000008137d61c08025444000000a0e0000090000c450780000000003107020000003e04df59a4000950f8137d6695112890000001c0800000164df10702
noncomputable def c1540trllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x6910cf3e064a8951a4400cf8192a0095110cf3e064a802544400cf8192a0000008137d66898001a4400038192a2546910000e064a8001a4400cf8192a
noncomputable def c1540trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2612648055838) c1540trlll c1540trllr
noncomputable def c1540trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x2604df599522546917cf3e064a802544537cf8192a0002540137d66918025445f3cf8192a0095113cf3e064a8001a44f3cf8192a2546913cf3e064a8001a45f3cf8192a
noncomputable def c1540trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x95117cf81329f8025444f3e04ca7e0006913cf81329f802544433e04ca7e0095114df59329f802544400e04ca7e00069100381329f8001a4433e04ca7e
noncomputable def c1540trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 671498414240090750) c1540trlrl c1540trlrr
noncomputable def c1540trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 671498428147570986) c1540trll c1540trlr
noncomputable def c1540trrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x6800e065c470002547d64df444c95112800001dc270000004df599709c00000137d61c90325444a000000240c00000000c41c9030000004df107240c00095000000d113
noncomputable def c1540trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x51a44a000000313c025468f3e065c470002547cf819711c000950f3e065c470002540cf819711c00006833e065c4700951a0cf819711c000068f3e065c47
noncomputable def c1540trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10492089943350343) c1540trrll c1540trrlr
noncomputable def c1540trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1a44a3cf3e0313c06912833cf80c4f25444a3cf3e0313c06912800cf80c4f25444a0000e0313c069128000380c4f25444a0033e0313c95112833cf80c4f
noncomputable def c1540trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1a3e04df456c00006838137d15b0002543e04df456c02546800137d15b01a44a7cf3e0313c95112937cf80c4f01a44a4df3e0313c00095038137d15b
noncomputable def c1540trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 671338294586903631) c1540trrrl c1540trrrr
noncomputable def c1540trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 671338299166919759) c1540trrl c1540trrr
noncomputable def c1540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 462203946060414) c1540trl c1540trr
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 163842285360745) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 28 4 6 0x4df3e07cf3e03cf3e00cf3e00033e00000e03e04df0e04df7d64df0004df8137d67cf8133cf8130cf8130038134df5930000138137cf4df3cf7cf3cf3cf3cf0cf3cf0033cf0000cf5937c40000c4000003000000), (unpackWindows 11 4 6 0x951a00001a00025425469100069100951151a44a01a44a25444a000009000000), c1540t⟩
theorem c1540tllll_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tllll.values = true := by
  decide +kernel
theorem c1540tlllr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tlllr.values = true := by
  decide +kernel
theorem c1540tlll_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 465093636133732) c1540tllll c1540tlllr (by decide +kernel) c1540tllll_closed c1540tlllr_closed
theorem c1540tllrl_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tllrl.values = true := by
  decide +kernel
theorem c1540tllrr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tllrr.values = true := by
  decide +kernel
theorem c1540tllr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 163892697554800) c1540tllrl c1540tllrr (by decide +kernel) c1540tllrl_closed c1540tllrr_closed
theorem c1540tll_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 465227585426276) c1540tlll c1540tllr (by decide +kernel) c1540tlll_closed c1540tllr_closed
theorem c1540tlrll_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tlrll.values = true := by
  decide +kernel
theorem c1540tlrlr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tlrlr.values = true := by
  decide +kernel
theorem c1540tlrl_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1892817102544555904) c1540tlrll c1540tlrlr (by decide +kernel) c1540tlrll_closed c1540tlrlr_closed
theorem c1540tlrrl_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tlrrl.values = true := by
  decide +kernel
theorem c1540tlrrr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tlrrr.values = true := by
  decide +kernel
theorem c1540tlrr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 671338294586630193) c1540tlrrl c1540tlrrr (by decide +kernel) c1540tlrrl_closed c1540tlrrr_closed
theorem c1540tlr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 671338160637337649) c1540tlrl c1540tlrr (by decide +kernel) c1540tlrl_closed c1540tlrr_closed
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1892816964015083392) c1540tll c1540tlr (by decide +kernel) c1540tll_closed c1540tlr_closed
theorem c1540trlll_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trlll.values = true := by
  decide +kernel
theorem c1540trllr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trllr.values = true := by
  decide +kernel
theorem c1540trll_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2612648055838) c1540trlll c1540trllr (by decide +kernel) c1540trlll_closed c1540trllr_closed
theorem c1540trlrl_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trlrl.values = true := by
  decide +kernel
theorem c1540trlrr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trlrr.values = true := by
  decide +kernel
theorem c1540trlr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 671498414240090750) c1540trlrl c1540trlrr (by decide +kernel) c1540trlrl_closed c1540trlrr_closed
theorem c1540trl_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 671498428147570986) c1540trll c1540trlr (by decide +kernel) c1540trll_closed c1540trlr_closed
theorem c1540trrll_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trrll.values = true := by
  decide +kernel
theorem c1540trrlr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trrlr.values = true := by
  decide +kernel
theorem c1540trrl_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10492089943350343) c1540trrll c1540trrlr (by decide +kernel) c1540trrll_closed c1540trrlr_closed
theorem c1540trrrl_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trrrl.values = true := by
  decide +kernel
theorem c1540trrrr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trrrr.values = true := by
  decide +kernel
theorem c1540trrr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 671338294586903631) c1540trrrl c1540trrrr (by decide +kernel) c1540trrrl_closed c1540trrrr_closed
theorem c1540trr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 671338299166919759) c1540trrl c1540trrr (by decide +kernel) c1540trrl_closed c1540trrr_closed
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 462203946060414) c1540trl c1540trr (by decide +kernel) c1540trl_closed c1540trr_closed
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 3) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 163842285360745) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 3407851217
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330e3cc3b300e30ccbc3320cc3b303200ccb00c1000c000c1c00370332
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033cfcf30f3cf3cf3ff3cf0cf3333cfc0f3300ccc0f3033cfccf3
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 3407891217
noncomputable def c1542tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003730c13c307f0c10030700c1000c0c030f00c030c1
noncomputable def c1542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30ecc038030ec0c3bc33200ccb033230cc8300e
noncomputable def c1542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1542tll c1542tlr
noncomputable def c1542trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3003cf00f3303cff30e0cc3b330e3cc38c033
noncomputable def c1542trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf3f3cffcf33033c3cf3c33ccccf3f33cf3cf3
noncomputable def c1542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1542trl c1542trr
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1542t⟩
theorem c1542tll_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tll.values = true := by
  decide +kernel
theorem c1542tlr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tlr.values = true := by
  decide +kernel
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1542tll c1542tlr (by decide +kernel) c1542tll_closed c1542tlr_closed
theorem c1542trl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542trl.values = true := by
  decide +kernel
theorem c1542trr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542trr.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1542trl c1542trr (by decide +kernel) c1542trl_closed c1542trr_closed
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 3407971217
noncomputable def c1543tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cb3032c00f4f3c1fcf04c0320cf0400c1c0307c0f0000c0c0f0c000733c1
noncomputable def c1543tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c3bcf0e03c38f30efcc3b0f0e0cc38f00efc03bc332c0cc8c332cc03b330e
noncomputable def c1543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1543tll c1543tlr
noncomputable def c1543trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cc0cf3cc3cfc0f30c3ccf0f3f00cf30ce300cfff0ecfc38ff0e0c338c0f3
noncomputable def c1543trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033fc3f3c0fccc3f33003cfcf3ff3cc3cf3333cfccf3cf3cc03f3
noncomputable def c1543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1543trl c1543trr
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1543t⟩
theorem c1543tll_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tll.values = true := by
  decide +kernel
theorem c1543tlr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tlr.values = true := by
  decide +kernel
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1543tll c1543tlr (by decide +kernel) c1543tll_closed c1543tlr_closed
theorem c1543trl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trl.values = true := by
  decide +kernel
theorem c1543trr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543trr.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1543trl c1543trr (by decide +kernel) c1543trl_closed c1543trr_closed
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 8527859217
noncomputable def c1544tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3700c100c37030d3ccc3f330000c03330cccc000c1
noncomputable def c1544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8fccdff3373032f33343ccd033370ccd333373ccd
noncomputable def c1544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1544tll c1544tlr
noncomputable def c1544trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cff30e300ccc0f30cc3b330e30ccbc332cc038f30e
noncomputable def c1544trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf3f3cffcf33033c3cf3c33ccccf3f33cf3cf3
noncomputable def c1544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1544trl c1544trr
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1544t⟩
theorem c1544tll_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tll.values = true := by
  decide +kernel
theorem c1544tlr_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tlr.values = true := by
  decide +kernel
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1544tll c1544tlr (by decide +kernel) c1544tll_closed c1544tlr_closed
theorem c1544trl_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544trl.values = true := by
  decide +kernel
theorem c1544trr_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544trr.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1544trl c1544trr (by decide +kernel) c1544trl_closed c1544trr_closed
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 2) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 8527867217
noncomputable def c1545tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccdf333700c1033370ccd3ccc3f330000c03330cccc000c1
noncomputable def c1545tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc038c332f0cc8300ecc0c80332cf334fccdff3370332
noncomputable def c1545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1545tll c1545tlr
noncomputable def c1545trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3303cff30e300cc00f30cc3b330ec0c38c30ef0c38f30e
noncomputable def c1545trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cfcf3ff3ccc0cff33cc3cf3033cf0cf3333cf3cf3
noncomputable def c1545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1545trl c1545trr
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1545t⟩
theorem c1545tll_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tll.values = true := by
  decide +kernel
theorem c1545tlr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tlr.values = true := by
  decide +kernel
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1545tll c1545tlr (by decide +kernel) c1545tll_closed c1545tlr_closed
theorem c1545trl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545trl.values = true := by
  decide +kernel
theorem c1545trr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545trr.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1545trl c1545trr (by decide +kernel) c1545trl_closed c1545trr_closed
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 8527875217
noncomputable def c1546tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x948771560f4001a1dc5583d00069f70c4580001a1dc3116000949f70c458000000000c40101a3df7dc54a0068f1df715282523df7dc54a0068f007715280000000000c00948f007715282523c77dc54a002521dc31160
noncomputable def c1546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x2523df70c2918068f7dc30a462523c770c291800093115921e00000c4566898068f1dc30a462523c0000283800000031070200000c4561c08000070c4566900069f71560f4000970c456493ca2400001c0800090031121e
noncomputable def c1546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2553320659005) c1546tll c1546tlr
noncomputable def c1546trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x68f2877dc84cd23ca7df7213368f2801dc84cda3ca0001dc2748f2801dc84cd23ca1df721330094800033c4c00000c41c903000011587240cf2a17df7df723ca8401df7dc8f2a11df7df7248f280000240d23ca0001dc27
noncomputable def c1546trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x48f29f7df721da3ca7df7dc8748f2877df721d23ca0077dc8768f2801df721da3ca1df7dc8700949c3113d6c94987df70c5701a61f7dc315c94981df70c572526001dc315c069800770c5701a6077dc315c001a70c44f5b
noncomputable def c1546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461565068779827) c1546trl c1546trr
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 266773303779186) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x7df7c77df0077df7dc1df7001dc31159c3117dc30770c0001c00c40000c0000), (unpackWindows 8 3 6 0x68025201a3c948f68f2923ca000240000), c1546t⟩
theorem c1546tll_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tll.values = true := by
  decide +kernel
theorem c1546tlr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tlr.values = true := by
  decide +kernel
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2553320659005) c1546tll c1546tlr (by decide +kernel) c1546tll_closed c1546tlr_closed
theorem c1546trl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546trl.values = true := by
  decide +kernel
theorem c1546trr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546trr.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461565068779827) c1546trl c1546trr (by decide +kernel) c1546trl_closed c1546trr_closed
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 266773303779186) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 8527891217
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032033040ccd333373330000c003300ccc000c1
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c0cf3333ccc033cc038330eccc38c0f3
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
