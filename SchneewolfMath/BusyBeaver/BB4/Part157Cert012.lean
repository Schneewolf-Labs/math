import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c1471M : Machine 4 := unpackMachine4 1033469197
noncomputable def c1471tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf48ca0711500f3be0561803cef800000003281015403cef80b1500f3be0000000006000004de9180000003cde5231500f3be0
noncomputable def c1471tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15889e778a92c6279de2a63189e778a9c46279de2a40029e778a9000b37a54362ac0000a1dc33000028740589e778a9
noncomputable def c1471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089933) c1471tll c1471tlr
noncomputable def c1471trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x66280000e0958880f355d01540000e0958a00003822c6203cd57631880f355d8ab079de2c4aac00f363d016203cd57711880f355d
noncomputable def c1471trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30cc00079d3000a001e6acaac00079d38ab0001e74d5860007c4e2c54001f13a3150007c4ec454001f1380001e6f483
noncomputable def c1471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22848928806) c1471trl c1471trr
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733397612721) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf33cdf37a40038000), (unpackWindows 15 3 5 0x186622ac1558562388c631896310162ac33115462a2c5402a80028000), c1471t⟩
theorem c1471tll_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tll.values = true := by
  decide +kernel
theorem c1471tlr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tlr.values = true := by
  decide +kernel
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089933) c1471tll c1471tlr (by decide +kernel) c1471tll_closed c1471tlr_closed
theorem c1471trl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471trl.values = true := by
  decide +kernel
theorem c1471trr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471trr.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22848928806) c1471trl c1471trr (by decide +kernel) c1471trl_closed c1471trr_closed
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733397612721) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 1036669197
noncomputable def c1472tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf48ca04002800050de65403eefc15c600fbbf00000000ca04b1500fbbf08c5403eefc000000f3794000000006000004de9180015403eefc331500fbbf0
noncomputable def c1472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32ae1f77cb1016203ed5755cc9f778a92ab87ddf2c62ae1f77cb18c627dde2a73189f778a9000a7dde2a40589f778a92c627dde2a79989f778a9
noncomputable def c1472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752784653) c1472tll c1472tlr
noncomputable def c1472trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38ce0000a1e015479bf8999ca00003828ab8000287b2ae0000a1e573203ed57405500003828c6203ed57731880fb55de66203ed5755ca0000382
noncomputable def c1472trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32ae0007dd3e338001f74c00280079ab2ab8001f74e2ae0007dd3cc54001f9bb9950007e6e5718001f938b150007e6e8c54001f9b80001e6f483
noncomputable def c1472tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733903533630) c1472trl c1472trr
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762491942237) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7d80f33cdf37a40038000), (unpackWindows 18 3 5 0x38ce655c8ab855715ccf331cc6318c4b1880b15719ccab315462a2c5402a80028000), c1472t⟩
theorem c1472tll_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tll.values = true := by
  decide +kernel
theorem c1472tlr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tlr.values = true := by
  decide +kernel
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752784653) c1472tll c1472tlr (by decide +kernel) c1472tll_closed c1472tlr_closed
theorem c1472trl_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472trl.values = true := by
  decide +kernel
theorem c1472trr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472trr.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733903533630) c1472trl c1472trr (by decide +kernel) c1472trl_closed c1472trr_closed
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762491942237) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 1046269197
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd3034f0d03343fc03c4f3000c0c300fc03f1
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff3c33b3ce33cf00e0c3b3f2cccb0f2003b30e
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 1055869197
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdc0c8c0d3c34ccd0ff00f100c03f003f03f1
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fccc333ccccf3cc3b0cec3cb3f2c03b3ce
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 1065469197
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc03730cd03fc7f031003c4300dcc0c40ffc33ff003fc000c00ff030ff0f031
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf30f333ff830f303fccc03e303fb3fcdccf343fcd300c8c3fe
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 1078269197
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c43f13034ff000c0cf00fc03fc
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe33cc0fe3f37032c0fb0fe
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 1087869197
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f3c3fb032c0fb3fe33343f130343fc00c03f003c4fcd
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 1094268897
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c80ce00ccc0d00c000c03c43cd
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 1094268977
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cdffc4c0d33343f1cfc40f100c000cc3c4ff1
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf0ce03cf0f3c0cb00e3f37fcd00c80ce
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 1094269097
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cf03200380ce30340cd00c003c03c43cd
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 1094269177
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f343cdcf34ccdffc4c0df3373f1c3c43f10ff003000f00fc03c4ff1
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3cf38cf30fcf0cec0380ce0fcb03203cb0f2cfc83ce
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 2383868817
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce33cc3cd00c00f13037032
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 15183868817
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc03f00380ce00cc0cd0f340f100c0c303037032
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 8796668817
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb0320f34fcd30c8c0d3c340f100c03300fc4ccd
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0cfcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 21596668817
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb0320f34fcd30c8c0d3c340f100c03f00fc4ccd
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc0ffcf380f333cc0cec33b00ec3cb3f2cc383ce
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 1126268897
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdf3c4c0df0370f100c0c0c03c4cf1
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf03333cc0fe3f37fcdc0cb0fe
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 1126269097
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d03340f100c0c3030f30f1
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0fef0cc03e0f373cdc0cb03e
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 2415868817
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdf3c4c0df0370f100c303003c4cf1
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf3f3cc0fe3f37fcdc0cb0fe
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 15215868817
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3370f100c3c3003c4c0d
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3333cf03ecf3703200f80fe
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 8828668817
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb0320f34fcdccc8c0d3c340f100c03300fc4ccd
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cfcff8cf30fcc0fec3fb03ecfc8ff2ccf83fe
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 21628668817
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83cd3f370320fc4c0d00c03f003c4ccd
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8cf30fcf0fe3fcb03e03f83fe
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 1158268837
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf0320f380f100c000c0330c0d
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 1158268857
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f303fcc03ce00fc80ff2003cc300d000c800f1000c000cc00034c032
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 1158268877
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc00e0f38c0d00c00cc03c7032
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 1158268937
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3cfcb332c3c83ce3c340f130340cc00c03300f33032
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 1158268957
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c00ccc330f31
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffce33cc3ce3037c0dc0c8fce
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 1158268977
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8f0dc0c80f100c00cc0f30c0d
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3cec3c83f2cfc80f3
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 1158268997
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8f0dc0c80f100c00cc0f30c0d
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3cec3c83f2cfc8333
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 1158269037
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce33cf00e33370320f380f1c3c4c3c00c3c3003f0c0d
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 1158269057
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c83ce03c403003f0c0d
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 1158269077
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffce33cf3cec0c8c0e0f38fce
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 1158269137
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff0ffc03f000c00f0c3c33f0
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f1c3f03fccff30f1
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcdff343cd3034ccdf3373cd
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffce33cf3ce033b0ce0f38fce
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 1158269157
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce33cf00e33370320f383f1cfc40f100c00fcc3c4c0d
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 1158269177
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20f38cf303c4c0d00c00fc0ff3032
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 1158269197
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20f38cf303c4c0d00c00fc0ff3032
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 1161468817
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f13037c3100c003130c40f1
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffce33cf3cec0c800e0f38fce
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 1164668817
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f303383ce03cf0320fc8c0d00c00f100c800e
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 8847868817
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33cf3f20f38ff3ccc8f0dc0c80f100c033030370f2
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 21647868817
noncomputable def c1509tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f1003c433f13ffc3cff00ffc3fff003fc0c3f0f0fc3c0f0000c0c0f000fc0cff0
noncomputable def c1509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff37ffcd03f34f3cdfcf343fcdfc334300d3c334fff103fc43ff1fffc433cd
noncomputable def c1509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1509tll c1509tlr
noncomputable def c1509trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300333ff3bffcef3f380fce33f383fce30f3bc0ce00f3bc00e303cbc0f23033bc3ce
noncomputable def c1509trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcfff03ffcc3fff0fff0fff00ffc00ffc03fff3f30cfccf3f3c00ff03ff
noncomputable def c1509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c1509trl c1509trr
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1509t⟩
theorem c1509tll_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tll.values = true := by
  decide +kernel
theorem c1509tlr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tlr.values = true := by
  decide +kernel
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1509tll c1509tlr (by decide +kernel) c1509tll_closed c1509tlr_closed
theorem c1509trl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trl.values = true := by
  decide +kernel
theorem c1509trr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trr.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c1509trl c1509trr (by decide +kernel) c1509trl_closed c1509trr_closed
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 1174268817
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3c3cb3f20f38f0dc0c80f100c03303037332
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 1177468817
noncomputable def c1511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c0c31f0c4f31
noncomputable def c1511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf334f0dfc37c0d3fc7ff1303430d
noncomputable def c1511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1511tll c1511tlr
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc3f33fcccf33f3bfcef3cc3cec03b0ce0fcb03203cb0f2cfcb3ce
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1511t⟩
theorem c1511tll_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tll.values = true := by
  decide +kernel
theorem c1511tlr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tlr.values = true := by
  decide +kernel
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1511tll c1511tlr (by decide +kernel) c1511tll_closed c1511tlr_closed
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 1180668817
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f30f383f2cfc80f3cccb0320cc8c0d00c00f13c370f2
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 1183868817
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f30f383f2cfc833303cb032ccc8c0d00c00f13c370f2
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 1190268837
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf0320ffb3fe03c70f100c300c3330c0d
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 1190268877
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8cf3c0fb03200f83fe03370f13034ccc00c0c3003c70cd
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 1190268937
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3cfcb332c3c83fe3c340f13034ccc00c030c3f33032
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 1190268957
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc3f303c83f20ff8c0d0c34fcc00c0ccc03c7032
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 1190268977
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303f83fe00f83cdc0c833e3034ccc03c4cf000c0c3030300cd
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 1190269037
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c4c0df0f0cfc00c0c30f0c3cfc
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf3c0f83fef33703200fb3fe
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 1190269057
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30ff8ffefff8c0df037cfc00c0cfc03c7032
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 1190269077
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33370f130340cd33f3cfc00c0c30f0c00f1
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf3f0f83fec0c803ec0fb3fe
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 1190269137
noncomputable def c1522tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c1522tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7ffc0ff33fc3ff00f1
noncomputable def c1522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1522tll c1522tlr
noncomputable def c1522trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3cd3f37fcd3337ccd30340cdc3343cd
noncomputable def c1522trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cc3fec0f80fec3fb3fe
noncomputable def c1522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1522trl c1522trr
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1522t⟩
theorem c1522tll_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tll.values = true := by
  decide +kernel
theorem c1522tlr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tlr.values = true := by
  decide +kernel
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1522tll c1522tlr (by decide +kernel) c1522tll_closed c1522tlr_closed
theorem c1522trl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522trl.values = true := by
  decide +kernel
theorem c1522trr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522trr.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1522trl c1522trr (by decide +kernel) c1522trl_closed c1522trr_closed
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 1190269157
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe33cc03e0f3703203f80f13034c3c00c0c3033f00cd
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 1190269177
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf3c0c83fe03c403033f0c0d
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 1193468817
noncomputable def c1525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cf3fec0f83fe3ffbccd3034ccd03c403030c7c31c3c7032
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  decide +kernel
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 1206268817
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343f13034ff000c0cf00fc00f1
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3fecff80fe3f37032c0fb0fe
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 1209468817
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343cd3037c0d33343f13fc4cf100c00f1f3c7ff1
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf3fe3ffbffe03fb0feff37032c0f83fe
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 1212668817
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cf03200c00f130343f2
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 1215868817
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe33cf03200c00f130343f2
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 2499068837
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03233cc0f100c000c0330c0d
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 2499068857
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc03cf003cc30f300fcc300d000c800f1000c000cc00034c032
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 2499068897
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf3003cc0d00c00cc03c7032
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 2499068937
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cfcfcb332c3c8cf33c340f130340cc00c03300f33032
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 2499068957
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c00ccc330f31
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ccf33037c0dc0cbcf3
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 2499069057
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cfc0c8cf303c403003f0c0d
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 2499069097
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0fc0c8cf3f3cc3cf
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 3782268817
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00e33cc0cd00c00f13037032
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 3814268817
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0c803e33ccc0d00c0c3003c40cd
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 8899068817
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3cfc3cb3f233ccf0dc0c80f100c03303037332
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 10182268817
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f1003c7c0f10cfc4ff31000c3003003cc7ff31
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf0c3cf30f300f3cc032cc034f0cdfc337c00e
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 10214268817
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc4300d0cfc400f1c03c733f13fcc70f31f3cc73030000c0303003cc7ff31
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cff0f3f30f3f00f830f300f3cc032000f8f0cdc0337c0cdfc337003e
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 11459068817
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf3f203cc3f3cccb0320cc8c0d00c00f13c370f2
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 15299068837
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03233cc3ff03c70f100c300c3330c0d
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 15299068937
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ffcfcb332c3c8cf33c340f13034ccc00c030c3f33032
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 15299069057
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33cfcf30ffcc0df037cfc00c0cfc03c7032
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 16582268817
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff00e33cc3ff3034ccd00c00f1c3c7032
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 16614268817
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc0fb03200f8cf3c334c0d03340f100c0c30c3c4ccd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 21705468817
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa001da8c05400ed92e000003b565c0540000382000a76ad034a89000783544a00001c780003563281941c0000a040000003281714a0000a040000000180000076ac600a528000281838a0000a04002800040d
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1da76ac0038000), (unpackWindows 9 3 5 0x151244a1283805441c5714a52940028000), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 21708668817
noncomputable def c1549tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa49c0000e0a529000071e000b16ad0340540000382949c0000e080003563281000a000103400045ab180000000006000001dab1800000000ca040029dab40d
noncomputable def c1549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94a478c651a9291e3194694a403c651a92900f1946452403c6518a8a463193694a4001e518a8a0007936015003b68b8054462da2e2a2878c64da9290007946
noncomputable def c1549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187826894622) c1549tll c1549tlr
noncomputable def c1549trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x94a403c632e92900f18cb94a4001e2ee92900078bb4524001e2ec000462d597000a001da8d149463194694a518c651a9294631946000003b565c002c6316a3
noncomputable def c1549trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x541e318d3015118c634e92946318cb452518c632ca8a46318cb452478c632ca8a1e318cb2a2803c632e5291e318cba4a478c632e52946318cb
noncomputable def c1549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187827882187) c1549trl c1549trr
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1187858553158) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46313c6203c631680ed8b5676ac0038000), (unpackWindows 7 3 5 0x5451149525294a402a00028000), c1549t⟩
theorem c1549tll_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tll.values = true := by
  decide +kernel
theorem c1549tlr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tlr.values = true := by
  decide +kernel
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187826894622) c1549tll c1549tlr (by decide +kernel) c1549tll_closed c1549tlr_closed
theorem c1549trl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trl.values = true := by
  decide +kernel
theorem c1549trr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549trr.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187827882187) c1549trl c1549trr (by decide +kernel) c1549trl_closed c1549trr_closed
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1187858553158) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 21718268817
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f370323c340cd33340f10fc4f3000c0c300fc0c0d
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30fff0cecf38cf3c03830ec3cb3f2003b30e
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 21721468817
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa77ad03400000032810000f58ca04002800040d994a0000a05b328000281000000006000001deb180294a0000a066d98000281
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa001de8db3a000081e015003becb800000ef5979b660041b4405680ef9d92b66001e8f5b3680009c12b660041b440540000382
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702506657) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1de77ac0038000), (unpackWindows 9 3 5 0x4db32b66d9b4056b665994a52940028000), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702506657) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 21724668817
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc8ccd3f370320fc4c0d00c03f003c4f0d
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcc3b0cec3cb3f2c03b3ce
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 21727868817
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3332c3c8ccd3f370320fc4c0d00c03f003c4f0d
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fcc0ffcf38c33c03b30ec338f33
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 21737468817
noncomputable def c1554tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f13c0c7fff0cc0c7f031cffc3cff00ffc30ff0000c00ff033fc0fff0
noncomputable def c1554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cdccf3430cd0c037300dcc3373ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c1554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1554tll c1554tlr
noncomputable def c1554trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fef03f8c0323ff37ffcd300fbcfcd0ff370fcdfcf340fcd33f373fcd
noncomputable def c1554trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fff0ffc03ff0c3cf30f3c0fff0ffe33ffbc3fec0ff8c3fe03ffbcffe
noncomputable def c1554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1554trl c1554trr
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1554t⟩
theorem c1554tll_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tll.values = true := by
  decide +kernel
theorem c1554tlr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tlr.values = true := by
  decide +kernel
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1554tll c1554tlr (by decide +kernel) c1554tll_closed c1554tlr_closed
theorem c1554trl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554trl.values = true := by
  decide +kernel
theorem c1554trr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554trr.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1554trl c1554trr (by decide +kernel) c1554trl_closed c1554trr_closed
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 21750268817
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0fc4c0d3334ff000c0cf00fc00f1
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3fe33cf0fec0cb03e03f83fe
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 21756668817
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcff8cf3c0f8cf23fcb0fe3f34c0d33340f100c03f00fc7032
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 21759868817
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3ffcffb03ec3f8cf33f34c0d33340f100c03f00fc7032
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 24259068817
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf30fcf03200c00f130343f2
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
