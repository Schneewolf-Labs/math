import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1472M : Machine 4 := unpackMachine4 25139875217
noncomputable def c1472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03400c10c037f0f0000c030f03c3c33001
noncomputable def c1472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc08f3cdfcf3403cd0c334f0cdfc33433cd
noncomputable def c1472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1472tll c1472tlr
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03fc00ff303fcc03f3cfcff3f3f00fc03f33c3cff0f3003cfc03e300cfc0330c3cc33f3
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1472t⟩
theorem c1472tll_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tll.values = true := by
  decide +kernel
theorem c1472tlr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tlr.values = true := by
  decide +kernel
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1472tll c1472tlr (by decide +kernel) c1472tll_closed c1472tlr_closed
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 823075217
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3023304c0d3c340c100c0c013c070c1
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cf33303cc33e3c0803ec0fb33e
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 2106275217
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20c0b3023c0b0c100c0c010304c0d
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03f0f3003f033330803ec0f80f3
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 14906275217
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080cdc33430203070c100c0c303004c0d
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0f3c3cc03f00fb03e030b0c2330b033
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 829475217
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0bc0d0c0b0c100c0c010304c0d
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf033fc0803ec0f80f3
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 768691237
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc080f303040300030c0d
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 778291257
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e30040c100c000c0004c0d
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 810291257
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0c130340020004c0100c000cc0300c1
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc03e0c0b3023c0b03e
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 771891277
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c000c3004002
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 775091277
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e30040c100c000c0004c0d
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 778291277
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c000c3004002
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 781491277
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c000c3004002
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 787891277
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c000c3004002
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 791091277
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e30040c100c000c0004c0d
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 794291277
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c000c3004002
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 797491277
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c000c3004002
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 803891277
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3304300100304000c000c0303000cc00c0c
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0033003cc03020cc3400cd00008003e
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 807091277
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200f80330304c0d00c000c3004002
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 810291277
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c304c0d0008c0100c000cc0300c1
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf03ecc08f0200f8033
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 813491277
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330cfc33f0f803e30f803300080c13034c0100c000cf004302
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 823091277
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200f80330304c0d00c000c3004002
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 829491277
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200f80330304c0d00c000c3004002
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 778291297
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c000c3004002
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 810291297
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0c13034c0100c000cc0300c1
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf03ecc08f0200f8033
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 768691337
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc080f303040300030c0d
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 778291357
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e30040c100c000c0004c0d
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 810291357
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x80c1c304c0d000700100c000cc030c01
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0803e3008302cc0b03e
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 778291377
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c000c3004002
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 810291377
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c304c0d0008c0100c000cc0300c1
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc03e0c0b3023c0b03e
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 778291397
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c000c3004002
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 810291397
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b3023034c02f00bc01030700c00c000c30070c1
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf03330cfc3330fbc3efc0803ec0f8033
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 813491397
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f300ccc3ef0f8c330c080c13034c0100c000cf00403e
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 768691437
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30203ccc0d3c340cd3cc003c00c0c300cc00c1
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 778291457
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc30200380330304c0d00c003c3004002
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 810291457
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0f8c02c304c0d300403000f303c0304302
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 771891477
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc00ecc08f02c038c02c304c0d300403000f303c0304302
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 775091477
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0c130340020004c0100c003cc0f00c1
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00e0c0b3023c0b00e
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 778291477
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c304c0d0008c0100c003cc0f00c1
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00ecc08f020038033
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 781491477
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0c13034c0100c003cc0f00c1
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00ecc08f020038033
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 787891477
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3304c0d0304c013c070c100f33303cc0c3000c30300cc303c
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0cc30ecc3b333003b3023c08c0203370cd0c0b00e
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 791091477
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x80c1c304c0d000700100c003cc0f0c01
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0800e3008302cc0b00e
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 794291477
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c304c0d0008c0100c003cc0f00c1
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00e0c0b3023c0b00e
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 803891477
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330d0c037300d00304cc3ccc0040cc1300f33330000f00330000c330300ccc00c3c
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccccf3003ccc03e300ccc0f30cc0b300200c08cccd303340ccd0c00b3302
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 807091477
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0f8c02c304c0d300403000f303c0304302
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 810291477
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cc03ecc08f02c0f8c02c304c0d300403000f303c0304302
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 813491477
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0b0c13034c023007c0100c003cc0f00c1
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccc33f0cc0f330fbc3efc0803ec0fb033
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 823091477
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d300b0c13304c0d3004f0100c003cc0f00c1
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf033cccc0f3c0f833ecc08f0200fb33e
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 829491477
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d30080c1c304c0d30f3c3c00c003cc0f0c01
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3fc0803e0c0b3023c0b03e
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 778291497
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0c130340023007c0100c003cc0f00c1
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300ccc3303cf00ecc08f020038c0e
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 810291497
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0b0c13034c023007c0100c003cc0f00c1
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf03330cc0f3c0f8c3e3c0bf0200fbc3e
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 768691537
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfcd3c34ccd0c080c10f0403c00c00f00cf0c0d
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 768691557
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc080f3030403000f0c0d
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 2048691577
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c203ccc0d00c003c0304302
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 8448691577
noncomputable def c1525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c203ccc0d00c003c0304302
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1525t⟩
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  decide +kernel
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 14848691577
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303403c0cf00c13cc0cf000c0c300cc0ff0
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f3f343020334ccd0f340c2
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 21248691577
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f300fc0c23f3430203ccf0d0f04c0d0cf003003c003c0304ccd
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 22528691577
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c203ccc0d00c003c0304302
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 23808691577
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c203ccc0d00c003c0304302
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 25088691577
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c203ccc0d00c003c0304302
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 768691597
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc080f3030403000f0c0d
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 778299217
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc0020c0800e030400d00c00013004c0d
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 810299217
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800dc034c0d30040c100c0001c0070c1
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f33c0803e3008302cc0b03e
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 2106299217
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3003c03e0c080c200cc00d3034c0100c00010304002
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 14906299217
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d0034c0d3304f010304fc13004ff00004f3000c0c3033c0301
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0fcc03f0ccc33e00cc0f303080020c083cd0334ccd3f3403e
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 778307217
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c0800e00ccc0d00c0c010304002
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 810307217
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0f8f0200fb0330c08c0d30080c100c0c01c307302
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 2106307217
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e03cc30200c00c130340c2
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 14906307217
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c200f80f330340cd00c0c300304302
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 2048715217
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc00f30340300304302
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 4611915217
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e00cc0f3303400200c0c010304302
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 4643915217
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03400cd0c30433c10ff043ff00c00430f0000c030300cfc000c1
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30003c003300ccc0f33000f8033e03f34000200c080f3e
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 8448715217
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc00f30340300304302
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 14858315217
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f030830e0cccc0d03340c100c0c303304302
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 14890315217
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf02fc0830203370cdcc08cc1f3040c100c0c30c304c0d
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc0f33ccff33c3cff3e0ccf33ef30833e3cfb333
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 14906315217
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d0334cc13f04c0d33c0ff000c0c303cc00c1
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f30fcc03f030833e0f34fcd0c08333
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 17411915217
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff0f300ff033003b00e03cf3023008302c30403030040c13034f02
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 17427915217
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0d0033730c10030430c10c0373001cf0040c30000c030300f0c33301
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc003f330cc033330ccc030e30c38c00e0f008030233038c033
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 17443915217
noncomputable def c1549tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03400c13c304f0f0000c330303c0c33001
noncomputable def c1549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30b300200c0b33cd0c33730cd0cf343002
noncomputable def c1549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1549tll c1549tlr
noncomputable def c1549trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccf333e300cf303e0cf0b33c2300f8333e
noncomputable def c1549trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc0f3f33cfc033f003cc003f300fcc33f
noncomputable def c1549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c1549trl c1549trr
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1549t⟩
theorem c1549tll_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tll.values = true := by
  decide +kernel
theorem c1549tlr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tlr.values = true := by
  decide +kernel
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1549tll c1549tlr (by decide +kernel) c1549tll_closed c1549tlr_closed
theorem c1549trl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trl.values = true := by
  decide +kernel
theorem c1549trr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trr.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c1549trl c1549trr (by decide +kernel) c1549trl_closed c1549trr_closed
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 21248715217
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0f33f343020fccc0d3c340c100c00f00f04ccd
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 22528715217
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc03f30340300304302
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 23808715217
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03080f330340300304302
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 25088715217
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3cc03f30340300304302
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 778331257
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd000b0c130f4cfdc004c0100c3c30f0300c1
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf00e00cf0333c0bf02f008302cc0800e
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 810331257
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70c130f4cfdc004c0100c3c30f0300c1
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf03ec0cc0f33c0bf02f008302cc0803e
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 829531257
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4c0230f7c3d33f4c010307c0c00c3c30c0070c1
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf03303cf0f3fc0803e0c0b3023c0b03e
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 771931277
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc304c3d33f4c0100c3c30f0300c1
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c03803303cff020c0b3023c0800e
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 775131277
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70c130f4cfd0004c0100c3c30f0300c1
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf00e00cc0f33c0bf02c008302cc0800e
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 778331277
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c3d33f7cfd30040c100c3c30f0330c1
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c03803303cff020c0b3023c0800e
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 781531277
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc304c3d33f4c0100c3c30f0300c1
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c03803303cff020c0b3023c0800e
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 787931277
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303d3c304303dc0304300100307c0c1c3030f00c03033c030000c300303c0c3cc0c
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03cfc0f3c00cc330eccc3800f30003bc3023cc080302cc3f7c002c0c0b000e
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fcc00), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 791131277
noncomputable def c1562tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c004c0c00c0c30f0c3c0c
noncomputable def c1562tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f703d03070c100f4c3d
noncomputable def c1562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1562tll c1562tlr
noncomputable def c1562trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc08c02f3f4002c00bc02
noncomputable def c1562trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cfc0e003b00e3038033
noncomputable def c1562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1562trl c1562trr
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1562t⟩
theorem c1562tll_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tll.values = true := by
  decide +kernel
theorem c1562tlr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tlr.values = true := by
  decide +kernel
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1562tll c1562tlr (by decide +kernel) c1562tll_closed c1562tlr_closed
theorem c1562trl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562trl.values = true := by
  decide +kernel
theorem c1562trr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562trr.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1562trl c1562trr (by decide +kernel) c1562trl_closed c1562trr_closed
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 794331277
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c008c3d33f7cfd30040c100c3c30f0330c1
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf00e00cf0333c0bf02f008302cc0800e
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 803931277
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c304c3d3033c0c00c0c30f0c0c01
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc03ec0f8033cc08f02f3f70020c0bf02
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 807131277
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc304c3d33f4c0100c3c30f0300c1
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0f803303cff020c0b3023c0803e
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 810331277
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008c3d33f7cfd30040c100c3c30f0330c1
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3fc0803e0c0b3023c0b03e
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 813531277
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00830230f4cfdf3f7c010307c0c00c3c3030070c1
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc03330cfc33c0f8c3e3c0bf0200fbc3e
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 823131277
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f7c0c10c0f7303d0c00400c1000c0f0303c03300c1
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cf0033003cf00f33cc08003e00c0b0302f0c0b003e
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 2) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 829531277
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc008c3df0f4cfd30040c100c3c30f0330c1
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03ecc08f02fc08033
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 771931297
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc304c3d33f4c0100c3c30f0300c1
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc00ecc08f02fc0b00e
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 775131297
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd000b0c130f4cfd0004c0100c3c30f0300c1
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3fc0800e0c0b3023c0b00e
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 778331297
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c3d33f7cfd30040c100c3c30f0330c1
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00ecc08f02fc0b00e
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 781531297
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc304c3d33f4c0100c3c30f0300c1
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00ecc08f02fc0b00e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 787931297
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c033003cc30fd00c0bc00ecc00400c1000c0f0303c030303d
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 791131297
noncomputable def c1575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c004c0c00c0c30f0c3c0c
noncomputable def c1575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f703d03070c100f4c3d
noncomputable def c1575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1575tll c1575tlr
noncomputable def c1575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc08c02f3f4002c00bc02
noncomputable def c1575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cfc0e003b00e3038033
noncomputable def c1575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1575trl c1575trr
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1575t⟩
theorem c1575tll_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tll.values = true := by
  decide +kernel
theorem c1575tlr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tlr.values = true := by
  decide +kernel
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1575tll c1575tlr (by decide +kernel) c1575tll_closed c1575tlr_closed
theorem c1575trl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trl.values = true := by
  decide +kernel
theorem c1575trr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trr.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1575trl c1575trr (by decide +kernel) c1575trl_closed c1575trr_closed
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 794331297
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c008c3d33f7cfd30040c100c3c30f0330c1
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf00e00cf0333c0bf02f008302cc0800e
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 803931297
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c304c3d3033c0c00c0c30f0c0c01
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf03ec0cc0f33c0bf02f3f4302cc0803e
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 807131297
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc304c3d33f4c0100c3c30f0300c1
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03ecc08f02fc0b03e
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 810331297
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc304c3d33f4c0100c3c30f0300c1
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0fb03303cff020c0b3023c0803e
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 813531297
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0c0b0c130f4cfd3007c0100c3c30f0300c1
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf03330cfc33c0f8c3e3c0bf0200fbc3e
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 823131297
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x313a809f72901a6000ead4069800068daa920000804000000320134ea027dca713a800054401ba4fbb170d3a800050c00000000600d368000180c4f60002243b8e93eec5c
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3770027e6ef1dc009f9bbee264fbaf5a7550000483000c000e64c00000643029d540013e9bb898011aed3771f75fb371dc7dd7ecdee2600137f406993eebd6
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 937262797) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x9f27dc00100018000), (unpackWindows 11 3 5 0x1dc7406ee3b8377189d4d3af71301a73aa80030000), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 937262797) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 829531297
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd30040c100c3c30f0330c1
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03ecc08f02fc0b033
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 768731337
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc3d33f43023033c0c00c3c3000300c1
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 768731357
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccfd0c080c100c3c30f030c3d
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 778331377
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c304c3d33f4c0100c3c30f0300c1
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303803303cc00e0c0b3023c0b00e
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 810331377
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008c3d33f7cfd30040c100c3c30f0330c1
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfc3ec0cc0f300fb03ecc08f02fc08c3e
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 14848731397
noncomputable def c1587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f430203cc0c100c3c30f030c3d
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  decide +kernel
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 22528731397
noncomputable def c1588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f33f430203cc0c130f4c0c00c3c30f0300fd
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  decide +kernel
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 25088731397
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fc30203cc3f30304c3d00c3c30f030cfd
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 768731437
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333f7cfd0c080c100c3c30f0f0c3d
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 778331457
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd000b0c130f4cfd3007c0100c3c30f0f00c1
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc0ef038033fc0800e0c0b3023c0b00e
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 810331457
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd300b0c130f4cfd3007c0100c3c30f0f00c1
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3ef0fb033fc0803e0c0b3023c0b03e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 771931477
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc304c3d33f4c0100c3c30f0f00c1
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c03b03303cff020c0b3023c0800e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 775131477
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd000b0c130f4cfd0004c0100c3c30f0f00c1
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf00e00cf0333c0bf02f008302cc0800e
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 778331477
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c3d33f7cfd30040c100c3c30f0f30c1
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f3fc0800e0c0b3023c0b00e
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 781531477
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008c3d33f7cfd30040c100c3c30f0f30c1
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00ecc08f02fc0b00e
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 787931477
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc00ef00cff0023c3f7f0fd00c08303dcc00400c13c0f000303c0c3f030fc0f030fd
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 791131477
noncomputable def c1598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c004c3c00c0c30f0c3c3c
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c3d03f703d03070c100f4c3d
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1598tll c1598tlr
noncomputable def c1598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c08302cc08c02f3f4002c00bc02
noncomputable def c1598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cfc0e003b00e3038033
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1598t⟩
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tll.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tlr.values = true := by
  decide +kernel
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trl.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trr.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 794331477
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c008c3d33f7cfd30040c100c3c30f0f30c1
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf00e00cf0333c0bf02f008302cc0800e
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 803931477
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c304c3d30f3c3c00c0c30f0c0c01
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc03ec0fb033cc08f02f3f7c020c0bf02
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 807131477
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc304c3d33f4c0100c3c30f0f00c1
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0fb03303cff020c0b3023c0803e
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 810331477
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c3d33f7cfd30040c100c3c30f0f30c1
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0fb03303cff020c0b3023c0803e
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 813531477
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00830230f4cfdf3f7c010307c3c00c3c3030070c1
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf03330cfc33c0f8c3e3c0bf0200fbc3e
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 819931477
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f7f0fccc00400c1fc3c0f03c000c0f0303c3c0f0fc
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f00fbf03ef00cff0020cff4f3fdfcff40302
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 2) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 2) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 2) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 829531477
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf008c3df0f4cfd30040c100c3c30f0f30c1
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03ecc08f02fc0b033
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 775131497
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xb00233f70c130f7cfdf0070013007c3c00c3c3000040c1
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0cfc0e00cfc33c03bf02003b302f0083023c08c0e
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 778331497
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb00230f4cfdf3f7c010307c3c00c3c3030070c1
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfc0e00cfc33003b00ecc08f02fc08c0e
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 781531497
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0c0b0c130f4cfd3007c0100c3c30f0f00c1
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc033c0cfc33c038c0e3c0bf02003bc0e
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 787931497
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc33f0ccc0ef3f4302f038c3df0040c130f0030f0c003cf0f0cfd
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 791131497
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df0040c100f4c3c00c0c30f0c3c3c
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ef0cc30203f4cfdf3f4c0e
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 794331497
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c130f4c0100c3c30f0f3c01
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc033f0ccc0e0008302003bc0e
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 803931497
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303ccc3ef3f4302f0f80c130f7c3c00c3c30f004cfd
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 807131497
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303ccc3ef3f4302f0f80c130f7c3c00c3c30f004cfd
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 810331497
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230f4cfdf3f7c010307c3c00c3c3030070c1
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfc3ec0cfc3300fb03ecc08f02fc08c3e
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 813531497
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3303ccc3ef3f4302f0f80c130f7c3c00c3c30f004cfd
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 823131497
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fbc330c08cfdf3f4c3e30f7c010304c3c00c3c30f0f00fd
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 768731537
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3cfc0ff3c3c00c3c300fc0cfc
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc30203cccfd03043c130f4ffd
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 768731557
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccfd0c080c100c3c30f0f0c3d
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 778331577
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c304c3d33f4c0100c3c30f0f00c1
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cf00ecc08f020038cce
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 810331577
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f008c3d33f7cfd30040c100c3c30f0f30c1
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cccfef3fb03300fb03ecc08f02fc0bc3e
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 2048731597
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff3ccccf03cfcfd0c08cf3f0f40c130f703c00c3c30f0f0cfd
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 3328731597
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70c100f703d30f3c3c00c0c30f0c00c1
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f0f3033f0cfcc08f02c3f4cfd0c080f3
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 8448731597
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff033cfcf3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03cc3f3333cffd30f4f3d33f4302
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 14848731597
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33f430203cc0c100c3c30f0f0c3d
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 16128731597
noncomputable def c1625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3f430203ccc3df0f7c3c00c3c300304cfd
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  decide +kernel
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 21248731597
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0c08cfd3ff40f303043fcfff3c3c00c3c30f3f0c3d
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 22528731597
noncomputable def c1627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13ff3ffc0304cfc00c3c30f0f3cfc
noncomputable def c1627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccff0ffc30233f43fd3ff40f3
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  decide +kernel
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 25088731597
noncomputable def c1628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff03ccffd0c083f330f7ffc0307c3c00c3c30f3f0cfd
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1628t⟩
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  decide +kernel
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 778339217
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008c3d00080c100c0c01f0070c1
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cf00ecc08f020038c0e
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 787939277
noncomputable def c1630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f30c0800e30380c130f4c0100c000cf004002
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  decide +kernel
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 787939397
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc3020038c0ef0040c100c000c3004c3d
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 787939477
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3df304c3dc307f010304cc1f00703c3004c3000c303000f0f01
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3cccc0f33c3830ecc3b033c038f020038302c3f4c02cc08c0e
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 787939597
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30230380c100c003cf004c3d
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 8477539217
noncomputable def c1634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e03ccc3d00c3c010304302
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1634t⟩
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  decide +kernel
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 810339217
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30230f4c02f0080c100c0c01f0070c1
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f0fb03303cf03e3c0bf0200f8c3e
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 8509539217
noncomputable def c1636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033cc3e3cf43023cf80c1f307c0100c0330fc04c3d
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1636t⟩
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  decide +kernel
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 771947217
noncomputable def c1637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f30038f02fc0b00e0c08c3df0080c100c0c01c307302
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1637t⟩
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 1) c1637t.values = true := by
  decide +kernel
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 775147217
noncomputable def c1638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230f4002c0080c100c000130070c1
noncomputable def c1638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00ecc08f02fc0b00e
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1638t⟩
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tl.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638tr.values = true := by
  decide +kernel
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 778347217
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08002f00b0c100c0c010304c3d
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cf00e3c0bf020038033
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 781547217
noncomputable def c1640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cf00efc0800e00cf302f008302c30403030040c130f4f02
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1640t⟩
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  decide +kernel
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 787947237
noncomputable def c1641tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc030fc300c0300c30000c0c0303c0c0cc30
noncomputable def c1641tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f4303dcc0f430c1cf00733010030730c1
noncomputable def c1641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1641tll c1641tlr
noncomputable def c1641trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c038f302f0038fc020c3f730fd3c0080302
noncomputable def c1641trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03cfc333003cfc0333f038030ef0c3bcc33
noncomputable def c1641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c1641trl c1641trr
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212029) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c1641t⟩
theorem c1641tll_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tll.values = true := by
  decide +kernel
theorem c1641tlr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tlr.values = true := by
  decide +kernel
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1641tll c1641tlr (by decide +kernel) c1641tll_closed c1641tlr_closed
theorem c1641trl_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trl.values = true := by
  decide +kernel
theorem c1641trr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641trr.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c1641trl c1641trr (by decide +kernel) c1641trl_closed c1641trr_closed
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212029) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 787947257
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f400c10c00730010c0f4300c00004f030000c0303000030c001
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc00f33c0380033300ccc00ef003803020c008f00200038300e
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 787947277
noncomputable def c1643tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc30f30c0f030030c30c30f00c03030000c30030300c33030
noncomputable def c1643tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c0c33030300ccc0300c0cc0030c00ccf0c0fc3000033c00c
noncomputable def c1643tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15408) c1643tlll c1643tllr
noncomputable def c1643tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c10c30400c1c0304c0c1cf00433010c00730010f0073301
noncomputable def c1643tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f700fd303f7c0fd0f0f73c3d3c304303dcc0f400fd
noncomputable def c1643tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1643tlrl c1643tlrr
noncomputable def c1643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248844) c1643tll c1643tlr
noncomputable def c1643trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc302f0c08fc0200c0b03020300b0c02c0008c0023c008cc02
noncomputable def c1643trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ec3038300ecc038f00ec0038c00eccc08f3020003bc00e
noncomputable def c1643trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c1643trll c1643trlr
noncomputable def c1643trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330e000ccc30ef0c38330e3f038030ef30383c0ecf03b030e
noncomputable def c1643trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3f03cfc333003cf00f3f30cc0333f00cc0c33c30cf0333
noncomputable def c1643trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1643trrl c1643trrr
noncomputable def c1643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c1643trl c1643trr
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 7 3 2 0xfcc3f0cc00), c1643t⟩
theorem c1643tlll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlll.values = true := by
  decide +kernel
theorem c1643tllr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tllr.values = true := by
  decide +kernel
theorem c1643tll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15408) c1643tlll c1643tllr (by decide +kernel) c1643tlll_closed c1643tllr_closed
theorem c1643tlrl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlrl.values = true := by
  decide +kernel
theorem c1643tlrr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlrr.values = true := by
  decide +kernel
theorem c1643tlr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1643tlrl c1643tlrr (by decide +kernel) c1643tlrl_closed c1643tlrr_closed
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248844) c1643tll c1643tlr (by decide +kernel) c1643tll_closed c1643tlr_closed
theorem c1643trll_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trll.values = true := by
  decide +kernel
theorem c1643trlr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trlr.values = true := by
  decide +kernel
theorem c1643trl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c1643trll c1643trlr (by decide +kernel) c1643trll_closed c1643trlr_closed
theorem c1643trrl_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trrl.values = true := by
  decide +kernel
theorem c1643trrr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trrr.values = true := by
  decide +kernel
theorem c1643trr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1643trrl c1643trrr (by decide +kernel) c1643trrl_closed c1643trrr_closed
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c1643trl c1643trr (by decide +kernel) c1643trl_closed c1643trr_closed
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 2) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 787947297
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd0c3f7300100304303d00030300c000c030303c0c03001
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0033300cfc033f0038300e00c08000e30038f00e
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 787947337
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cc00f3f0038f00200c08f00e0c0f7300100304000c000c0f0300c03030fd
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 787947357
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f4003dcc00400c10c0f4300c00004f030000c03030000303001
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00cc00f33c0380033300ccc00ef003803020c008f00200038300e
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xf0fc300), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 787947377
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cc00f3f0038030200038f00e0c3f400c10c0f4300c000c0f030cc004f002
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 787947437
noncomputable def c1648t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c033003cfc00e3c00803023c03800c10c0f4303c000c0f030cc00430fd
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1648t⟩
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  decide +kernel
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 787947457
noncomputable def c1649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dcc004f00100304303c000c0f030000f03001
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf00ef00cfc00e3c008030200038300e
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1649t⟩
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  decide +kernel
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 787947477
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c033003cfc00e3c00803023c03800c10c0f4303c000c0f030cc00430fd
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 787947497
noncomputable def c1651t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f00ccf033f0038f00200c08f00e0c0f7f00100304303c000c0f030cc00430fd
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1651t⟩
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651t.values = true := by
  decide +kernel
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 787947537
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4f3720101a200016356648000201000d374f310068934c9d40000000c804068b26e9ac01a2e9ba6b00003a79b98000000006000003279b983456026ae600036993cc4
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc000e24c0034f378933457a64dd98d15cdd37668acc000120c00066e43028acc0013498d15800030201a2c9e5774068ba795dd00000190c08d1a809a65e
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28071787181) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x134e9e593ccf379ba7a64dd37326e269800100018000), (unpackWindows 5 3 5 0xd1345715980030000), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28071787181) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 787947557
noncomputable def c1653t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccf00ef00cfc00e3c00803020c03800fd00304303d0c0f000303c0c0003ccc00430fd
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1653t⟩
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  decide +kernel
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 791147217
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x2c008c3d00f703df0f7c01030700100c000130070c1
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033303bc0ec0cff02003b302f0083023c0b00e
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 794347217
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02000b002300b0c100c0c010304c3d
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc00ecc08f02fc0b00e
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 2077547217
noncomputable def c1656tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc043c01cf007fc010c0073001000c0c030330c3f001
noncomputable def c1656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0083c3dcf0f4f002cc304303dfcc0400c10c307303d
noncomputable def c1656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209665) c1656tll c1656tlr
noncomputable def c1656trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc0e00c3bc30e3c0380c0e3cc08000ef003bcc0e
noncomputable def c1656trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300f003cfc0f30c03cfc333c0cc0c33f30cfc333
noncomputable def c1656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c1656trl c1656trr
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c1656t⟩
theorem c1656tll_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tll.values = true := by
  decide +kernel
theorem c1656tlr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tlr.values = true := by
  decide +kernel
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209665) c1656tll c1656tlr (by decide +kernel) c1656tll_closed c1656tlr_closed
theorem c1656trl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trl.values = true := by
  decide +kernel
theorem c1656trr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656trr.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c1656trl c1656trr (by decide +kernel) c1656trl_closed c1656trr_closed
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 14877547217
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3302f00830233f40fdc3f7cfdc307c010307c3000c0c303004c3d
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc0fcc3fc3cfc3303cc03fc0cfc0e00cf00efc0800e3038c33
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 803947217
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3d03f70fd30040c100c0c30f0c30c1
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc3ef0fb033fc0803e0c0b3023c0b03e
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
