import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c1469M : Machine 4 := unpackMachine4 815369257
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03200f8fcd0f373cdff370c1f0040c1033003033c3cf0c33000d
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 815369277
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c0c803e3f343cdcf37fcd03070ccf007cf000c0cf003330c1
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 815369337
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2957a117652000080400000032018bb203aafc1b171d4abe8011a03aafc08d480002018bb403a9571d9e000754c013403a9571d948007990000000006008d480079902378001d5300021d4abe8
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x234680ea8ab8bb2000120c14680ea8ab6c687529b79b170000c9e00287529b780468000483ca480000e09b171d57d656a480000e080021d57d358bb203cf8968d88007729a362a55e8e4002000068e
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18925698597) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a9403a80038000), (unpackWindows 12 3 5 0x8bb2d8d000a51b16c5d1a34146808d765246a40020000), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18925698597) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 815369397
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10f340c1c304cc103330cc00c0cf0f3c3c01
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf3300fb03e3f37fcdc0c8c33
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 815369437
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0040c130f00fcc3f3cf000f3c3000c0c3033c303c
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30ccfcdff37032f3343cd03370cd33373cd
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 815369457
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1f3c00fc00c303033c30fc
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0c803ec0f8fcd30343cdcf37fcd
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 815369477
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c0103040fc00c0cf0f3c30fc
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3e30cf032cf34fcdff3403e
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 815369597
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034ccd33040c1c307cc1c3f303c03f0cf000c3030f3c3c01
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcccf3f3cf3f3c0fb03200f8fcd0f373cdff34c33
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 2095377217
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c133040c1c307cc10004cf0f3c00f000c3030c3c3c01
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c33c0fb03200f80feff373cd3f370cd00340cd0f34032
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 14895377217
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xd3f07fc10f040c1c3073c10004cf0f3c00f000c3c30c3c3c01
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3f8c3300f8032c0c80fe3f343cdcf34ccd03370cdf337fcd
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 2095385217
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370c13307cc1f3c3c0100c303033c00c1
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30cc03e3f37fcdc0cb03e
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
noncomputable def c1480M : Machine 4 := unpackMachine4 14895385217
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf370c13337ccdf3c3c0100c3c3033c00c1
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cc03e3f37fcdc0cb03e
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 8495393217
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20be8007d31eeaa03bf0940021d93b2d0000c64e04755480002010000000c80404580efc25eeaa03b27817dd1d8c9d8011603b27835548007790000000006008b48007790000876327608b48000201
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3bab00ec64fd570001d8fc04b00ec64fec1603b3acfbaa8000483041603b3acc8bc000763f5f6076317397dd0000a9e0020763173aa92000038282fac64e1a56920000382000800016380458000483
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1639903214421) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b1803b00038000), (unpackWindows 12 3 5 0x82fabeebbaaafb00021d82c105808bd55245a40020000), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1639903214421) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 17455393217
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf370c10f37c0100c0cf0f3c00c1
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303fcc3eff3703200f8c33
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 815409297
noncomputable def c1483tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x98d0016d54c41a03ab55004c00ead548374005b5500021e7cc34000000006008d48007990d6aa001e641b0680ead54
noncomputable def c1483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x836a001d5371aa8000b1d011a03cf8940000003201263479f1fa08d48000201d6aa0000805baa8000b1d
noncomputable def c1483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2258379458536) c1483tll c1483tlr
noncomputable def c1483trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20d81e7c6be6a480000e0b552000038200080001a3b106cf8f8696eb403cf9571ad00f3e556c1b3e3e1a404c4f8f869
noncomputable def c1483trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13003cebcdb0680f3af3c41a03cebcdbad0000adb011a000120e0dd0007aab2634001eaaf1ad0000adb
noncomputable def c1483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 655014479550) c1483trl c1483trr
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 655653631309) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3cf803cc0038000), (unpackWindows 14 3 5 0x31ad375a263506e804c6b55262106c3106b60d011a46a40020000), c1483t⟩
theorem c1483tll_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tll.values = true := by
  decide +kernel
theorem c1483tlr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlr.values = true := by
  decide +kernel
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2258379458536) c1483tll c1483tlr (by decide +kernel) c1483tll_closed c1483tlr_closed
theorem c1483trl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trl.values = true := by
  decide +kernel
theorem c1483trr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trr.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 655014479550) c1483trl c1483trr (by decide +kernel) c1483trl_closed c1483trr_closed
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 655653631309) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 815409437
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00400c10ccf00f3c0fcf0f3f00ffc0f0f0000c00f300cfc0fff0
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff3000f80f3e0c0cc3fcd3ff34f3cd3c33433cd03f37c032
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 815409497
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc13c007f0013fcf00f3c0fcf3ff3c3ccf3f03c0ccf3f0f0000c0f0f03c0f3f33c
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f3fc3cff0333c3cc33f3000fbf3cdf00c833cd3c337f0cd3cf343033
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 815409557
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8e7774d404680f3f250008a7774d4000775320123520000804000000320100013f66844046a9ceedc052203abb700469d4eedc000879fb2d000000001802352001e6400003bba9900000aeea740046b9ceedc
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x14880f3bfb011aa776fac046b9ddbeb011a000120c0023bba6ce002879fa3980469d5dbeb00080001a388dbb9ce7756a480000e088db9d4e775a46e001d5348db80ea775236ea739dd40022bba6ce
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2715147589) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1e7e73baa774eaebbba577403cdce729ce3a9c03a80038000), (unpackWindows 6 3 5 0xa0291011a46a40020000), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2715147589) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 815409597
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4580efb250000fb32b108b480002010000000c804000598caa4000000006008b480077900000c632a900021df69ac
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ed38930116000120c00031954830001665520d69200003820012c631954004d98c6550012fb31954002000058e
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2313119309) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x77d8077beccb318c6300038000), (unpackWindows 4 3 5 0x11645a40020000), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2313119309) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 14895417217
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d03c3400c13c0040c0100f04fcf03cfc0f0f0000c0f030033c0fff0
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f033f830330c0fc0f32000fbc0320cf343fcd00cc800fe
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 815425217
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03ef00c8003e3cf37f0cd0cf37f3cdfc037f00100307f0f0000c0f0f03c004f0cd
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfcff3f3fc3cff0333c3cc33f3ffcf83f3e3fcfbf33e0ccf8f33e03cf83033
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 11055433217
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x257b16e356404ab62dc750001678c80404580edc25257a76e356495ec5b16e822d200008048b480076900000000060000062cf180257a76c5ba00000003201
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ab716ecb000916e2d5c0458000483000876e2cbc045b71693f00098b4aababdd00ed8e20008000163800262cf58e0000dc59e4abdd362d8e2
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551020065666) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22dc1db86e2d16c4ed8e2cf6c5a03b40038000), (unpackWindows 6 3 5 0x95e8095011645a40020000), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551020065666) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 23855433217
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff03cfc30ff00ff80cf2000f830330cf3400c103f0403f0000c0f0f03c007c032
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 815449237
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03200f8ffd0ff73fdfff40c1f333c01c03003033c3cf033330c1
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 815449277
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0fbffdcff4ffdc0cb0c1f0040c1333003033c3cf0f3303fd
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 815449337
noncomputable def c1494tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x236718c6ae08d980f1ab8236678c6ae00021d56c34000000006008d48007a900000ab62a400024556c34
noncomputable def c1494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc804046c62ab6c2352000080404680eab6c237603c55508dd9e31554237718c55500469e2ab6c
noncomputable def c1494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 609214297428) c1494tll c1494tlr
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11b155a78c0468000483011a755a78db3746318aa6cdc03c62a9b371e318aa0008ab61b58002000068e236718a9d65a920000382236603a9d6404680f5da5011a78d7734046c635dcd236678a9d65b3700078aa
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95506945) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xab622ab1d568c6278c4078c62a3c5403a80038000), (unpackWindows 5 3 5 0x11b3011a46a40020000), c1494t⟩
theorem c1494tll_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tll.values = true := by
  decide +kernel
theorem c1494tlr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tlr.values = true := by
  decide +kernel
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 609214297428) c1494tll c1494tlr (by decide +kernel) c1494tll_closed c1494tlr_closed
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95506945) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 815449357
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03200f8ffdfcf43fdfff433df0040c1333003033c3cf0f330f3d
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 815449377
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff7c3df0040c133f7c0c3330cf000c3c30f3c3ccc
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcf8c33f0cfc3e0cf803efff703230f8f3e
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 815449437
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004cfcf3f3cf000c3c3033c3c3c
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf03200f8ffd33f7cfd0ff7ffd
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 815449457
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f3cfcf007cf000c3c3033c3c3c
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf03200f8ffd33f7cfd0ff7ffd
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 815449477
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c33c0c8ffdfff403e0307cfcf007cf000c0cf033f03fd
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 815449557
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cfffd0ff4ffdc0cbcfcf007cf000c0cf033f00c1
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 815457217
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c33fff43fd3ff703233f40c1f0f7cf000c0cf0f007cfd
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 2095465217
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70c13307cc1f3c3c0100c303033c00c1
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe30cc03e3ff7ffdc0cb03e
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 3375465217
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1ff043c103070c1cf07cf0c0070f000c00f033c3c01
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcfec3f8cfe30cf03200fbffdcff4ffd00c80fe
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 4655465217
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc0f33fb03200fbcfe3ff40c10ff7cf000c0cf0f007ffd
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 5935465217
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff4c0100c0cf0f3c3c01
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f03330cccfefff703200fbcfe
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 11055465217
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff7c0100c0cf0f3c00c1
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0cccfe00f8c3ef0fbcfe
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 12335465217
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd03043fd3ff4c0100c0cf0f3c3c01
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03300f8cfef3f8c33
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 14895465217
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0304cfdf3f7cf000c3c3033c3c01
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f8c33f0cfc3efff703200f8cfe
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 16175465217
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3f33fb03200fbcfe3ff40c10ff7cf000c0cf0f007ffd
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 18735465217
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30cfc3333fb03200fbcfe3ff40c10ff7cf000c0cf0f007ffd
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 22575465217
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff7c0100c0cf0f3c00c1
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc33f0cccfec0c803ef0fbcfe
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 23855465217
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3f33fb03200fbcfe3ff40c10ff7cf000c0cf0f007ffd
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 25135465217
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3e3ff7ffdc0c80c133f7cf000c0cf0f0043fd
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fcfffef3f8ffe30cfc3f
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 17455473217
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfff0fb03200f8c333ff40c10ff7cf000c0cf0f007ffd
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 815489237
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf830330030433fdf00c803cc03f30000c000c0f0f000330f001
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 815489437
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff03ffc0cff0f3fcfcff3f03c3c3f0f0f0000c3f030fc3c3f0fc
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0ccf3fdfcff7c0323c3f7f0fdffff0f0010030433fd
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 815489457
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330cff7c032000f8f001000c0f0f003ff000c1
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 815489597
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303303fcc3ffdf00c8003e3c00400c1000c0f0f003ff033fd
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 5935505217
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2000058e5a480000e0a4920000382d2e57ee750404580efba5832403bee9404adfb9d41649200008049583efdcb022d200008059248007790000000006008b480077905ca0fbf72c00000003201
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x969677de5deba59df7977d2e403be17d728000763f2560001d8fc04a80ef85f9418000247c04580004838324000120d72d3efd5e6941877dfb2ab061df7eca2574fbf579ab06000091f
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568294062) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3efd3bee03bc0038000), (unpackWindows 16 3 5 0x2574b96804ac192d2e44ac1728560c94195d2e5a5808b649245a40020000), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568294062) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 9775505217
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd03f04033d03cf4f001000c0f0f000fc000c1
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c30cf0f33c0ffe033c8003e00ff83033
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 11055505217
noncomputable def c1521tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03043c1f0f43f000c0cf0f3c3c01
noncomputable def c1521tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf83f23ff7ffdc0c803e
noncomputable def c1521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1521tll c1521tlr
noncomputable def c1521trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3fff8c33f0cc3fe03f8cfef3f8ffe
noncomputable def c1521trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3fcfff3303cccf
noncomputable def c1521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1521trl c1521trr
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1521t⟩
theorem c1521tll_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tll.values = true := by
  decide +kernel
theorem c1521tlr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tlr.values = true := by
  decide +kernel
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1521tll c1521tlr (by decide +kernel) c1521tll_closed c1521tlr_closed
theorem c1521trl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521trl.values = true := by
  decide +kernel
theorem c1521trr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521trr.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1521trl c1521trr (by decide +kernel) c1521trl_closed c1521trr_closed
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 12335505217
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffdf00c80fc10fc0400c10cff43ff03c00433f0000c0f0f003fc03301
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c0f0f030cc030f0c33c03fe03ff8cff230fc80ff2000f83033
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 16175505217
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83f23ff7cfd0ff7ffd0f07c010307cf000c0cf00fc3c3d
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff30ffc3ff3fcffefffbcfe03f8cfe0ff8c33
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 18735505217
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c83f20ff4ffdfff7c010307cf000c0cf00fc03c1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0ccffe03f83fefff8c3f
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 22575505217
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff703203f43fd3ff7c010307cf000c0cf00fc03c1
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33ffcff3ffbffe00f80fe0ff8c33
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 23855505217
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdc0c83c10ff4ffd0fc3c0100c0cf0f3c00c1
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33ffcff3ffbffe00f80fe0ff8c33
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 25135505217
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320fc8ffd33f43fdfff7c010307cf000c0cf00fc03c1
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcc330fccffe03f83fefff8c3f
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 11055513217
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x3df711120001000002c3800047dc44b0e11b9473df89c626e50000134d89b9400004d74b2440000070289b9400005c7400000000c40100001c443100442c90001cf100000000000c0000007dc4430010b2400001004010b0073df25
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x9626c0013825e589b0005e0979626c0013960c010b3df718470046cf7dc958e589b0005e5839626c000794cc010b000009030001073df70bdb96201781b6e6e58801cc6d59b96201381b6e6e58801cf55fa58950001cc3f
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 19290004270) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x1cf7cf7dc0005c00137dc4401cf0001c0000), (unpackWindows 8 3 6 0x11b95b9629626c011b0042c42c9000100000), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 19290004270) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 17455513217
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c032000f833fd3cff7f3fd3c007f001000c0f0f0fc3c000c1
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff0ff03ffc3fff0c0cff0330cff8f3fefcff8f0ff
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 23855513217
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320fc8ffd33f43fdfff7c010307cf000c0cf00fc03c1
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc330fccffe03f83fefff8c3f
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 2095681237
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cffe0ffb3fefffbcf2c0c8cf20304030c033c01c30403e
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 2095681277
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb0f233cb032f30403203cb0c1f0040c1c330030c0c300ccf30cc1
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3cc0ffff8c33333f3fe03f83fe00fb3f23fcbff2c0f8ffe
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 2095681297
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2c30703233cbc0100c300c30040c1
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333fffe0ffb3fe3ff8033
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 2095681357
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf3ff803e0ffbffe33c80c1c0c8c0100c300cf007cf2
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 2095681377
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c803ef0cb03230c8cf233040c1c30700c00c3030f007cc1
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffff8c33f03c3fecff8cfe03fb0fef3f8ffe
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 2095681397
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccffff83fe3ff8c33f3cb03233cbc0100c300c030403e
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 2095681457
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cb0c1c0cbc0100c303c30040c1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333cffe00f83fecffbffe
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 2095681477
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f30703230c80c1c30703c00c3030f004cc1
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe30ccc0f0ffb3fec0f80fec3f8ffe
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 2095681497
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cffe0ffb3fefffbcf2c0c8cf20304030c0f3c01c30403e
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 2095681557
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23307cc1c0c80c100c303cf0070c1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c33333f3fe00fb03e0ff8ffe
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 2095681577
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffff83fe3ff8c33f3cb03233cbc0100c303c030403e
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 3375689217
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cffe0ffb3fefffbcf2c0c8cf2c304030f0040c1c03403e
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 4655681217
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cffe0ffb3fefff803e33cbcf2c304030f0040c1c0cb03e
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 5935681217
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec0c8cf2f3c80c100c0c01f0070c1
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c033cff8ffefff8c33
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 8495681237
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c10307f0cf0070c1cc3300c0c330f000c00f00030f0c
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30ccffefff8c0f0ff80fec3fbcf2c0c8cf200fb3fe
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 8495681257
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f0040c1c304f0c00c030ccc33f0c
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c33333f3fef3c803e0ff8ffe
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 8495681337
noncomputable def c1547tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22d200008040459f74b640117bdd2d900026e96b2c0000000060000052d689000087a5acb004580f4b64
noncomputable def c1547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11603cf298002000058e22d2001e6488b7ef7465900016b448048b780f465922de7dd19656920000382
noncomputable def c1547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1547tll c1547tlr
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x117ba59f6c8bcef7ba4f01167a59f6c8bc80fba4f0116000120c8bc8007a4f22f27dee93d6f61f7bdd25bd8001f7496f600fbdd20117bdcf2f88b79f7b9b222dfbdee6c80459f73cbe00094b597196f66f7bdd2
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599014750642) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fba5adba58f4b6f743ee803d00038000), (unpackWindows 5 3 5 0x116f011645a40020000), c1547t⟩
theorem c1547tll_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tll.values = true := by
  decide +kernel
theorem c1547tlr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tlr.values = true := by
  decide +kernel
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1547tll c1547tlr (by decide +kernel) c1547tll_closed c1547tlr_closed
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599014750642) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 8495681377
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e3c307c0323c3c8f001000c0330cccc3000c1
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cfcc0cc3333ccccf33fe030fbcc3e0cff83033
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 8495681397
noncomputable def c1549tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14b3c8048b480002010000000c8040459f72a64000000006000004a96790011603ca990045ef72a64
noncomputable def c1549tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22fa7dee2c804580f1ca622fa03ee2c8002000058e22fa7dc99448beef726515a480000e088b48007892
noncomputable def c1549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600893761105) c1549tll c1549tlr
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x117b953b6c8bcef7b94701167953b6c8bc80fb9470009b952cbc8bc800794722f27dee51c045800048301167dc73d8045ef71cf65f587def7280024a965be5f58001f7297d600fbdca5f59bdef7280021e54b2f
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 601009666226) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fb952db950f2a6f723ee403c80038000), (unpackWindows 5 3 5 0x117d011645a40020000), c1549t⟩
theorem c1549tll_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tll.values = true := by
  decide +kernel
theorem c1549tlr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tlr.values = true := by
  decide +kernel
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600893761105) c1549tll c1549tlr (by decide +kernel) c1549tll_closed c1549tlr_closed
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 601009666226) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 8495681457
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc1c0c80c1c304cc13cf3f3c00c033cccf3c01
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fffe30ccccf0ffb3fef3c803ec0f8ffe
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 8495681537
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32af20100015abc8048b4800020100087956ab004580f2adc0000000c804002318caac00095632ab0000559579000000000600000319579000012ad5e400024aacaac
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1172ab195c0459e5565722ee001e51c045b18c6570117563195c00255955be00092ad56f804580f1ba6000800016388b480078920008c6556f80458000483
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1551020065666) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x255a9e55ab2ac6540794aacab18c6300038000), (unpackWindows 4 3 5 0x11645a40020000), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1551020065666) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 9775689217
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0d0c3730d0034fc1ff0700d0f040c1c3070f000c00f0f0073c1
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30ccffefff8c0f0ff80fec3fbcf2c0c8cf200fb3fe
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 11055689217
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ec0f8cf2f037032f3cb0c13307c0100c30300307cc1
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cccf3f3cf3fe3ffbf3eccf8f3e0ffbffe
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 12335681217
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9b6739cc2026c786730809b4339cc200019cb6a988b48007692011603b6a98000432dabe5a480000e08004e730b49001e784ad240000003201000000006008b4800020100130cc2d24002000058e
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10cc255c0006730957002b9ce60dc00a9e19837002b0ce60dc04580f09570008784a4bc000661248300010949e4c004e7396da001e7865b68004c3396da0116000120c8ba8007837
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67378285770) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x673986727864f096730866003c00038000), (unpackWindows 6 3 5 0x7808b22d200240020000), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67378285770) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 14895681237
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cc1f307032f0040c100c3030f0330c1
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3333ff3fe00fb03e0ff8ffe
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 14895681277
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff8c33f3cb03233cbc0100c3c0c030403e
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 14895681297
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2c30703233cbc0100c3c0c30040c1
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333ffffe0ffb3fe3ffb033
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 14895681337
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fcffe00f83fefff8cf20307032f0300300030c0cf007cf2
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 14895681377
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8cf2f3c80c100c3c0cf007032
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffffef0f83fe3ff8c33
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 14895681457
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff8c33f3cb03233cbc0100c3c3c030403e
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 14895681497
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfffff83fe3ff8c33f3cb03233cbc0100c3c3c030403e
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 14895681537
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3c0040ffc0cff0f3fc0fff030fc3c3f0f03c000c00ff0fc0f003fc
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff0c0cc30ff3c3fc03fe0cff8f0f203f07c032000f80ffe
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 14895681597
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff8c33f3cb03233cbc0100c3c3c030403e
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 16175689217
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbcc1f03703203070c100c3030f004cc1
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c3333ff3fe00fb03e0ff8ffe
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 17455681217
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfffff83fe3ff8c3300f8cf2f3c80c100c3c01c0cbc3e
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 18735681217
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff30ccffefffbc3300f8cf2f3c80c100c3c01c0c83fe
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 21295681237
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304fccff33c01c3303cc00c000c03333cc
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe30cccff0ffb3fe33cbcf200f8ffe
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 21295681277
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8cf2f0040c1c3073cc3f330cc00c00cc0f33fcc
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe30ccc3f0ffb3fe00f80fec3f8ffe
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 21295681477
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cbc0103070320ff0ffc00c0cfcf3f3ffc
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc33f0cfc3f0ff8ffef0f8cfef3fbffe
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 21295681537
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303233cbc0103043c10ff0ffc00c03f003f3ffc
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3f33ffcff3ffbffe00f80fe0ff8c33
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 815889337
noncomputable def c1571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3c0c803e30cfc010304c0c00c000cf033c0d
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  decide +kernel
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 815889357
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x37c010307c0c00c000c3030001
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0f333cc03ef034032c0c8c33
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 815889377
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330ccc3ef0fbc33c0c80c1f037c0c00c0c0cf00403e
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 815889437
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00400c103cf0f03c0ccf03f3c0ffc033f03cfc00f30000c3f0303c3c0fff0
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff30c0cc003e03cf8f0f33ff340fcd0ff3433cdfc034f0cd3cf37c032
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 2) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 815889557
noncomputable def c1575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c30f3c3c0cf0f3000c0330ccc3f30
noncomputable def c1575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf034cc1f3040c1fcf3c01fc070c1
noncomputable def c1575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1575tll c1575tlr
noncomputable def c1575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb332c3cbccd03370cd3337032
noncomputable def c1575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccf330cfb33e30cccf3
noncomputable def c1575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1575trl c1575trr
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1575t⟩
theorem c1575tll_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tll.values = true := by
  decide +kernel
theorem c1575tlr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tlr.values = true := by
  decide +kernel
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1575tll c1575tlr (by decide +kernel) c1575tll_closed c1575tlr_closed
theorem c1575trl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trl.values = true := by
  decide +kernel
theorem c1575trr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575trr.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1575trl c1575trr (by decide +kernel) c1575trl_closed c1575trr_closed
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 815969337
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c6a005eef571a82f7bbd0001ac4c8048b480002010000000c80569a8000b9d22e20bdf550045defad4422d2005f55004582fad24000000006000006b5899000097d6b0b08b8def7d54
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b8deefab301177d6a38c8b48007a935c597bddfa8045800048322e20bbeacc0026b585ce5c58005dfa9692000038222e20be99a48b8defa6690008000163971602f77ea
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1587761085373) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbeb57be817d6b58bdee0bdc00b8000), (unpackWindows 5 3 5 0x1171011645a40020000), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1587761085373) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 815969357
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf430fd03c0400c1fc0f40fcc3c0040ccc000c0f0cc00f300301
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3000f830333c3cc0cf200fcbc0320cff43ffd003c80ff2
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 2) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 815969377
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cf8c33c0c80c1f0f7ccc00c0cccf00403e
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 815969437
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c010ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333cf032f0f4cfdf3f403e
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 877761257
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c33000bc0200f80c1c304c0c00c3030c004cc1
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 877809277
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc008ccdf3340c13c33f0c0337c0cfcc0c0c0cc003030c3c303cc030c
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fccccf3f0cff3e30ccf33f0fbcc200f80c2cc0bf02c30833e
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 877817277
noncomputable def c1582tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c0cc0f3000c0c30f0c3f30
noncomputable def c1582tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0c34f0dfc34c0d0c040c10037c0d
noncomputable def c1582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1582tll c1582tlr
noncomputable def c1582trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30bf02030b0c2f008302f334002c00b302
noncomputable def c1582trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc33f0f833efcfbc33
noncomputable def c1582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1582trl c1582trr
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1582t⟩
theorem c1582tll_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tll.values = true := by
  decide +kernel
theorem c1582tlr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tlr.values = true := by
  decide +kernel
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1582tll c1582tlr (by decide +kernel) c1582tll_closed c1582tlr_closed
theorem c1582trl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582trl.values = true := by
  decide +kernel
theorem c1582trr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582trr.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1582trl c1582trr (by decide +kernel) c1582trl_closed c1582trr_closed
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 877825277
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02f3370020337f0c0304ccdf033f303033c3000c0c303cc0f0c
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fccccf3f0cff3e30ccf330cf803ef0fb0c2cc0bf02f308f3e
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 877761337
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e303003000300c1
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 877793357
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33300bc0200f80c10034c0c00c000c0004002
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 877809357
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f00803e0304030303000d
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
