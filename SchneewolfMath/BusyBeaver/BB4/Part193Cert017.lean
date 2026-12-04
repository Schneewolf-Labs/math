import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1442M : Machine 4 := unpackMachine4 8577879297
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40f13333cccc3c700c3033c3000c0c300033c0c
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30cfc33c03fff200cf3f2f3f43f23fcb033
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 8705879297
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c40f000c0c303cc000c
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc3cf0fc33f00f0fc80330cccc0f
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 8769879297
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3f200cf00f33300f100c0c3000300fd
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 8833879297
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ccc03c40fd0030c0c00c0c30f0c3c0c
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cf00f303c3f203c8cf2f3c8033
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 8897879297
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23f300f103f400c00c0c303cc0ccc
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfcc3cf0fc33f00f0ccc0f30fccc0f
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 7681895297
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0fd0fcb30f03c4ccc3f30f3000c0c300fc03f1
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 7681903297
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f03f43f2cc3cfcc03c4f3000c0c3033303f1
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 7681911297
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f03f43f2333003030c00f1
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 7745919297
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f20f0c00f33300f100c0c3003300fd
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 7809919297
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f20f0c0f100c0c3033300fd
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 7937919297
noncomputable def c1452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f033c3f20f0f00f33300f100c0c300cc00fd
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  decide +kernel
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 8065919297
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c3f20f0f30f03c4ccc3f3033000c0c303cc00fd
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 8193919297
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30cf000c0c303cc0ff0
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3c30ff43320fcb00f
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 8257919297
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0f0c0030c0f00f03f4fcc03c4f3000c0c3033303f2
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 8385919297
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f20fcc0f100c0c3033300fd
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 8449919297
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4fcc03c4f3000c0c300cc0ccc
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f3ff43f20fcf30f
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 8577919297
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc800f1003f4030c000c030300003030cc
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cc00f0c03c00f30c0ccf033fc0cc03f3
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 8705919297
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc0fd0fcb00f03c4ccc3f30f3000c0c300fc03f1
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 8769919297
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c3f20fcf30f0fc4fcc03c4f3000c0c3033300fd
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 8833919297
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fc83f3cc3cfcc03c4f3000c0c3033300fd
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 8897919297
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fc83f3cc3cfcc03c4f3000c0c3033300fd
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 9092967297
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40f230c7c3103c4cccf33300c00c000c3030031
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cccef338003ffc80ce0fcb3f23fcb0ce
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 9348967297
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc80ce000cc3100c000c33300f1
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 9540967297
noncomputable def c1465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc80ce000cc3100c000c33300f1
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1465t⟩
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  decide +kernel
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 9732967297
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc80ce00ccc3100c000c33300f1
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 9860967297
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3103c70f13333ccc00c000cc030c31
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c03330cfc33c338cce3fcbff2033bcce
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 9988967297
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fcc30c4f31003030c00c00f00fc0ccc
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf0ccc0f30fc80ce00cc3f3
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 10180967297
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f230c4f3103c4ccc00c000c0c30fcc
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f300cc33303cf00f
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 8968175297
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203380f100c0ccc30c400d
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 8968215297
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203380f100c0ccc30c400d
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 8968231297
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10034fcc30c4f3133c0ff000c0c303cc0ccc
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf0cc83f203343cd00c80ce
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 8968263297
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203380f100c0ccc30c403d
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 8968295297
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c0ce0cf43f2c03c3f13cc40f13f3003003c0ccc30c403d
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 8968303297
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203380f100c0ccc30c403d
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 8971391297
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec03c0320fc800e30c40f100c0c3033300cd
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 8971415297
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c430310f0c430cc0cfc03ff00f33030f003cc03f3000cc000300c0c03c300ccc03cf0
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c3ccc0f30c3c00ce000380c0e3003c0f32030c8033203f3400cd0333403cd000c803f2
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 8971431297
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd0c3303031003c433f0000c030300c3c03ff0
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c000e003380f3203f34003200cc803f2
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 8971463297
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c4c3df330c3100c0c303333c31
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03c0cec338cceffc800e0fcb3f23fcb00e
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 8971471297
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3c40fdc3f4c31f0c4ccc00c0c30f3300f1
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03c0cec338cce003b00ecfc8ff2ffc8c0e
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 8971495297
noncomputable def c1481tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe39dd991d4a0073bb8a52801ceee28ee800384c002801ceee28ea0073bb8000000006028ee8000180000e000d85014a0073bb8
noncomputable def c1481tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x53639a16c40038e685b1003639a16c68ed8e685b1a53639dd9900000003281a3b639dd99014d8e77664753639dd99000380085b1
noncomputable def c1481tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3639047780) c1481tlll c1481tllr
noncomputable def c1481tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x752839df34400a0e77cd1a3a839df34414a0e77cd1051c39df345d470e77cd1a53639a16c68ee80085c1000039df3469470e77cd1
noncomputable def c1481tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d470000ea20000042e8780004d0ba1e051c0003a880000065382051c000e7d5d4700039f5a51c000e7d40004ef9382
noncomputable def c1481tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837377940689) c1481tlrl c1481tlrr
noncomputable def c1481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013683680689) c1481tll c1481tlr
noncomputable def c1481trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x293be76e814a0e6872e752839a1cba94a0e6872ea3a80021cb800a0e6872e751c01cfa8a9470073ea200280021cba8ea0e6872e
noncomputable def c1481trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28ea4ef9dd2751d3be774a9474ef9dd200293be77480004ef9dd205293be76e9d4a4ef9dbaa5293be76e81474ef9dd2
noncomputable def c1481trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811675778490) c1481trll c1481trlr
noncomputable def c1481trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7529342e9b800a4d0ba6ea3a9342e9b814a4d0ba6e051d342e9b9d474d0ba6e75293be774a94a4ef9dd20001342e9ba9474d0ba6e
noncomputable def c1481trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29b6007345f01d801cd17c1b6007345f76d801cd17c076000040f051c042e9d9d47010ba76a51c042e9d9dd8000040f
noncomputable def c1481trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837443557998) c1481trrl c1481trrr
noncomputable def c1481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88666512850) c1481trl c1481trr
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87778868898) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x73b80731cd000200018000), (unpackWindows 16 3 5 0xa3bb4a6dd4d829ba3b6006e94a3a940529475000a528e751c0a380038000), c1481t⟩
theorem c1481tlll_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tlll.values = true := by
  decide +kernel
theorem c1481tllr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tllr.values = true := by
  decide +kernel
theorem c1481tll_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3639047780) c1481tlll c1481tllr (by decide +kernel) c1481tlll_closed c1481tllr_closed
theorem c1481tlrl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tlrl.values = true := by
  decide +kernel
theorem c1481tlrr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tlrr.values = true := by
  decide +kernel
theorem c1481tlr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837377940689) c1481tlrl c1481tlrr (by decide +kernel) c1481tlrl_closed c1481tlrr_closed
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013683680689) c1481tll c1481tlr (by decide +kernel) c1481tll_closed c1481tlr_closed
theorem c1481trll_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481trll.values = true := by
  decide +kernel
theorem c1481trlr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481trlr.values = true := by
  decide +kernel
theorem c1481trl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811675778490) c1481trll c1481trlr (by decide +kernel) c1481trll_closed c1481trlr_closed
theorem c1481trrl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481trrl.values = true := by
  decide +kernel
theorem c1481trrr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481trrr.values = true := by
  decide +kernel
theorem c1481trr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837443557998) c1481trrl c1481trrr (by decide +kernel) c1481trrl_closed c1481trrr_closed
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88666512850) c1481trl c1481trr (by decide +kernel) c1481trl_closed c1481trr_closed
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87778868898) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 8971511297
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec03c0320fc800e30c40f100c0c3033300fd
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 9102567297
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c80f130c7c31c3c7ccc00c7c0c00c0c0c3333031
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f333bccec00fff2033b3f2f3c83f23fcb0ce
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 9550567297
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0030fc80ce300cc3103c4ccc00c0c0c00c40f2
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 9742567297
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c80f130c7c31c3c7ccc00c7c0c00c0c0c3333031
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f333bccec0cfff2033b3f2f3c83f23fcb0ce
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 9870567297
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c3c7c3103c40f2c0c7ccc00c7c0c00c0c0c3330c31
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03cc33f33b033f0cc0cec338ff20fcb3f2ffc8cce
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 10190567297
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f203380f10cc4f3103c8fcc00c4f0c00c0c0c3330c31
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0c3f30fc33cff3003ccf3cccf0f3cfcf00f
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 8980967297
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0fc80cec03cc3100c033033300f1
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 9048167297
noncomputable def c1489tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1da85c1d51ae9000872c749a000dd50003a170714000000006024eb0000180000e000dc50ee9000872c
noncomputable def c1489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5c85c2b240772170ac93b5c85c2b2400380085b96b5a85c1d500000003281000085c0a05d2680085b9
noncomputable def c1489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019687143252) c1489tll c1489tlr
noncomputable def c1489trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeb855ae8ee900756ba6ba401d5ae8ee9010b83600000194e080002e053820000042e079ae9010b836
noncomputable def c1489trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6b5c042e50c077010b9433b5c042e50e4d7000040f3b5ab855ae9ad6ae156ba01dc000103dd270000b23
noncomputable def c1489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31857923770) c1489trl c1489trr
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003333823193) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2170021600200018000), (unpackWindows 12 3 5 0x6ba47749d2735ae3b5c03b9d26b5ad3b5a03b40038000), c1489t⟩
theorem c1489tll_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tll.values = true := by
  decide +kernel
theorem c1489tlr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tlr.values = true := by
  decide +kernel
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019687143252) c1489tll c1489tlr (by decide +kernel) c1489tll_closed c1489tlr_closed
theorem c1489trl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489trl.values = true := by
  decide +kernel
theorem c1489trr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489trr.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31857923770) c1489trl c1489trr (by decide +kernel) c1489trl_closed c1489trr_closed
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003333823193) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 9240167297
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xda14e08003800a6c101e0054b364000006538201de054a1900000003281000000006000038003814000ea6d205000029b4281
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e00536d4df0d0000d2b3c2c002a4dcef8000ad4bd690000100e1ad0000403000ea965f090840000403d210000100c078000050f
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1366558) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14da0152029a00280018000), (unpackWindows 10 3 5 0x21ad3e1a3be003c0077eb48d21084200038000), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1366558) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 9432167297
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f0030fc80cecc0c0f10cc4f3133300303030f0c30c40f2
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 9560167297
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c433103c4ccc00c0c0c3c30031
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc30c00fc03f303033b003300cf03
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 10072167297
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc43313cc40f13330fcc00c0c0c3c30c31
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3330fc80ce0f3b0f3
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 10200167297
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc83313cc40f13330fcc00c0c0c3c30c31
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 8987391297
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3320fc80ce30c40f100c0cf033303cd
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 8987415297
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4fcc30c4ff000c033033c0ccc
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c0ce0f343320fcb00f
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 8987431297
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c0ce0cc83f2c03c0f130c4f31333003033c0ff03f303cd
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 8987455297
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3320fc80ce30c40f100c0cf033303fd
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 8987463297
noncomputable def c1499tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4fcc30c7c3133c0ff000c0c303cc0ccc
noncomputable def c1499tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7f3d03f4cfd30f7c3d03c7cf1ffc4f3d
noncomputable def c1499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1499tll c1499tlr
noncomputable def c1499trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c38c0ef03830e0cc83f23ff7ffd00c800e
noncomputable def c1499trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cfce0338ccef33bfce
noncomputable def c1499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1499trl c1499trr
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499tll_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tll.values = true := by
  decide +kernel
theorem c1499tlr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tlr.values = true := by
  decide +kernel
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1499tll c1499tlr (by decide +kernel) c1499tll_closed c1499tlr_closed
theorem c1499trl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trl.values = true := by
  decide +kernel
theorem c1499trr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trr.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1499trl c1499trr (by decide +kernel) c1499trl_closed c1499trr_closed
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 8987471297
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f103f43fd33c0ccc00c0c303cc0c31
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0338ccec03c30e0fc800e3038f0e
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 8987495297
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13f30c313cc4ff000c0cf00fc0ccc
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c0ce0ff43320fcb00f
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 8987503297
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc4ccc00c0cf03fc0fcc
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c0ce0ff43320fcb00f
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 8987511297
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c0ce0cc83f2c03c0f130c4f31333003033c0ff03f303fd
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 9054567297
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3030fc80cec03c0f130c4f31333003003c03f03f303f1
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 9118567297
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0ce0c0c0f100c0ccc30c43f2
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 9246567297
noncomputable def c1506tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c43031000c70031300c7f00c0c333300c000c0300c3c03330cc
noncomputable def c1506tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2cc3c8f0f2fc3c8c0f2f03c800f2003c700f1c03c830f2
noncomputable def c1506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c1506tll c1506tlr
noncomputable def c1506trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0cc3033000fc00300c0fc0ce0000f00cef0fc800ce3033b0003
noncomputable def c1506trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3000f3003cc0c3f030c000ffcc0c00c30cc0f33033cc0f00c3
noncomputable def c1506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c1506trl c1506trr
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1506t⟩
theorem c1506tll_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tll.values = true := by
  decide +kernel
theorem c1506tlr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tlr.values = true := by
  decide +kernel
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c1506tll c1506tlr (by decide +kernel) c1506tll_closed c1506tlr_closed
theorem c1506trl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506trl.values = true := by
  decide +kernel
theorem c1506trr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506trr.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c1506trl c1506trr (by decide +kernel) c1506trl_closed c1506trr_closed
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 9374567297
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0338303c03c0f100c0ccc30c43f2
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 9438567297
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc4ccc00c0c0c3c30031
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f0c3c03c3030fc80cec00f303
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 9566567297
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c0030c0f00f03c43f200c0ccc30c40ce
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 9758567297
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c33303383cec03cff103c4cf130c40303330fcc3cc43f2
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 10014567297
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0ccc3f2033b00f03c4c313cc4ccc00c00f03f303f1
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 10078567297
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0338333c03c0f100c0ccc30c43f2
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 10206567297
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc33303cf00f0fc8f3103c4fcc00c0ccc30c40ce
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 9124967297
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103c8c31f0c40f13333ccc00c0c0cf030031
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccfef3fb003ffc80fe0fcb3f23fcb0fe
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 9572967297
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03f0030fc80fe300cc3103c4ccc00c0c0c00c40f2
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 9764967297
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4ccc00c0c0cf033ccc
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33fbcfec0cc0fecfc8ff2ffcb0fe
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 9892967297
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3103c70f13333ccc00c0c0cf030c31
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03330cfc33c3f8cfe3fcbff203fbcfe
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 10212967297
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc83313cc40f13330fcc00c0c0c3c30c31
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 9000191297
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d03340f1c3c4c0df330c3100c0c303333c31
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec03c0fec3f8cfe3fcbff2c0c83f2cfc803e
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 9000231297
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc803e03f80f100c0ccc30c4c0d
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 9000263297
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fb00f0fc80fe33f80f130f4c3100c0cccf0c7c3d
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 9000271297
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f130f4c3100c3c303333c31
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3fbc3ef3f7c320fc80fe
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 9000303297
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c0fe03f43f2c03cc3d03c43f130c40303330fcc3cc4f3d
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 9000311297
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f203f80f100c0ccc30c4c3d
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 9003391297
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c3c4ccdf334c31f0c4ccc00c3c30f3300f1
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec03c0fec3f8cfec0f8c3ecfc8ff2ffcbc3e
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 9003399297
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccfef3fbc3e0fc8c3e03fbccd03c4ccd30c4030f0c0cccf0c7c32
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 9003463297
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f4c3100c3c303333c31
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3fbc3ef0c83f230f80fe
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 9003471297
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccfef3fbc3e0fc8c3e03fbcfd03c4cfd30c4030f0c0cccf0c7c32
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 9003511297
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c4cfdf3f4c3100c3c303333c31
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 9006575297
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc80fec03c0f100c0ccc30c400d
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 9006615297
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc80fec03c0f100c0ccc30c400d
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 9006631297
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10034fcc30c4f3133c0ff000c0c303cc0ccc
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cc0fcc3cf0f0fc80fe0f340320ccb00f
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 9006663297
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc80fec03c0f100c0ccc30c403d
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 9006695297
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4f3103c4fcc00c00f03330c31
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cf0fc33cc0f0fc80fec03f30f
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 9006703297
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0fc80fec03c0f100c0ccc30c403d
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 9012967297
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c3f203fb30f03c4c313cc4ccc00c03f03f303f1
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 9016167297
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fc80fecc3cf3103c4fcc00c0ccc30c43f1
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 9019367297
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc80fe30c403033300f1
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 9086567297
noncomputable def c1539tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x75529240d0001d00a490341d074029240d1d42000001f280000000000c0000070000d0140001cd5564051d42028d55f28
noncomputable def c1539tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d3c001f41b000085563585475080a3557d60000854a3585400075559240d0000800a358541d080028d6150742054a35854
noncomputable def c1539tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127669322944564) c1539tlll c1539tllr
noncomputable def c1539tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1d3cd54a3504074f00028d4141d3c000a350400003555850101d3cd55f41b1074f3557d06c0000000031404000700028d41
noncomputable def c1539tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x41d40001f6e04000855648d6101d40001f6e04000854a48d610001cd5563504000800a48d611d08002923584742054a48d61
noncomputable def c1539tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 289511755124033) c1539tlrl c1539tlrr
noncomputable def c1539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 289510861033580) c1539tll c1539tlr
noncomputable def c1539trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74028d54f8000029235d2200001648d7488000000a3551e41d40d55f6e040000003147020000155851c0800005563551e
noncomputable def c1539trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xa355200c741d55f6cf4200740a48d7608741d01f6cf4200075528d54f8741d54a3553e0007407db3d08001d55f6cf42
noncomputable def c1539trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127667913577790) c1539trll c1539trlr
noncomputable def c1539trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x74f40a35529fc01d028d5567774f40000029fc01d028d5605b41d40d54a812c07503555a04b00000a35559dd07500002a04b00860d55648dc07500002a04b00860d54a48dc01d000000a0f00860000a48dd08180002923742060d54a48dc07503552a04b
noncomputable def c1539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1490372611) c1539trl c1539trr
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8041073728385) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x3557c001f35558a35555649529200a49558d54a34028d35528000a0000c0000), (unpackWindows 11 3 6 0x74201d074001d41d40075000741074f01d3c00080001c0000), c1539t⟩
theorem c1539tlll_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tlll.values = true := by
  decide +kernel
theorem c1539tllr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tllr.values = true := by
  decide +kernel
theorem c1539tll_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127669322944564) c1539tlll c1539tllr (by decide +kernel) c1539tlll_closed c1539tllr_closed
theorem c1539tlrl_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tlrl.values = true := by
  decide +kernel
theorem c1539tlrr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tlrr.values = true := by
  decide +kernel
theorem c1539tlr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 289511755124033) c1539tlrl c1539tlrr (by decide +kernel) c1539tlrl_closed c1539tlrr_closed
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 289510861033580) c1539tll c1539tlr (by decide +kernel) c1539tll_closed c1539tlr_closed
theorem c1539trll_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539trll.values = true := by
  decide +kernel
theorem c1539trlr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539trlr.values = true := by
  decide +kernel
theorem c1539trl_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127667913577790) c1539trll c1539trlr (by decide +kernel) c1539trll_closed c1539trlr_closed
theorem c1539trr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539trr.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1490372611) c1539trl c1539trr (by decide +kernel) c1539trl_closed c1539trr_closed
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8041073728385) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 9214567297
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fe0f0c0f100c0ccc30c43f2
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 9278567297
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36d938200000536a78003800a6c101e0054b3a40000065382000ea6da190000000328100000000600003800381401de054a19000029b6ca1
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4014db5701e0053756df0d0000d2b3c34002a4dcef8000ad4b86b4000100c00029b54034210000100f4840000403d690000100c078000050f
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 983930818) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x14db0152029a00280018000), (unpackWindows 10 3 5 0x21ad3e1a3be003c0077eb48d21084200038000), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 983930818) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 9406567297
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0fe0f0f30f03c4c313cc4ccc00c03303f303f2
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 9470567297
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83313cc40f13330fcc00c0c0c3c30c31
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfc30c3c303fb003cc0f3c3
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 9598567297
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0f0c0030c0f00f0fc8f3103c4fcc00c0ccc30c40fe
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 9726567297
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fe0fcc0f100c0ccc30c43f2
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 9854567297
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc800fe0fcc400f1033c830310f0c430cc000c03f0c0f3300f31
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf30f3cc00f3303ccf0fcf3f803f3cc3f80cfe0f3f8c3f3
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 10046567297
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc3f203fb00f03c4c313cc4ccc00c03f03f303f1
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 10110567297
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0fe0fcf30f0fc4f3103c4fcc00c0ccc30c43f2
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 10174567297
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f03f83f3cc3cf3103c4fcc00c0ccc30c43f2
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 10238567297
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f03f83f3cc3cf3103c4fcc00c0ccc30c43f2
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 10305775297
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4ccc00c3c30c033ccc
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff2000f3f230cbc320fc8ff2
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 10369775297
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf33403103c70f13030ccc00c3c30c033ccc
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2000f0030fcb3f2f0c80f2c3c8ff2
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 10433775297
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffc8003f0c83f2f33403230cb3f2
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 10817775297
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0c33000f100334000c000c030303c0c0c00c
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c30030003f00030c0c803f20000cc003
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 11073775297
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4ccc00c3c30c033ccc
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff200cf3f230cbc320fc8ff2
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 11137775297
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334ccc00c3c30c033ccc
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00ccc33f0ccff2f0c83f2cfcbff2
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 11329775297
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4ccc00c3c30c033ccc
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fff200cf3f230cbc320fc8ff2
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 11457775297
noncomputable def c1558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300303ff00003030f0000c030303c0c033f0
noncomputable def c1558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3430cd00f3400f10c33003cc03f3000cd
noncomputable def c1558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1558tll c1558tlr
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c00cf00f3c000f0cfcc0ff33003cc0f3c00cc00f300fc8303200cc80f32000cc03f3
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1558t⟩
theorem c1558tll_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tll.values = true := by
  decide +kernel
theorem c1558tlr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tlr.values = true := by
  decide +kernel
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1558tll c1558tlr (by decide +kernel) c1558tll_closed c1558tlr_closed
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 10305783297
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d3333ccc00c3c303030031
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb003c3c83f230cbc3203cb3f2
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 10433783297
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc33400d03c70f1c034cccf333c3000c0c303030031
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00fcfc8ff2ffc80f2c3c8c32f334032f0c83f2
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 10625783297
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00fcfc8ff2ffc80f2c3c8c323337ccdf0c83f2
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 10817783297
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003400cdc00c400f100037300c0c330f030000c030300c0300031
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f3000c3003cc00c00f2303c83032cc3340032cc0c803f2
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 11073783297
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700d3333ccc00c3c303030031
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb033c3c83f230cbc3203cb3f2
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 11137783297
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c700d3333ccc00c3c303030031
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33c03fff2c0ccc330fcb3f2f0c80f2c3c8ff2
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 11265783297
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03370cd00340f1c3c700df330c0c3330cf000c3c30f3c0031
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f3fc83f2cfcbff203c8c32f0c8fcd0f373cdff370f2
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 11457783297
noncomputable def c1566tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31c00c7300c0c33330ccccfc0f3f0000c0f0300cfc0300c
noncomputable def c1566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd03f3730cd00f3703cd0033700cdc03c4000d3003430cd
noncomputable def c1566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1566tll c1566tlr
noncomputable def c1566trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f32003cb0f3233cc83f320c0cb303233f343fcdcff340f32
noncomputable def c1566trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303cf30f3f30f33003c03cf30fc8c033303c803f2c0fc830f3
noncomputable def c1566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1566trl c1566trr
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1566t⟩
theorem c1566tll_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tll.values = true := by
  decide +kernel
theorem c1566tlr_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tlr.values = true := by
  decide +kernel
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1566tll c1566tlr (by decide +kernel) c1566tll_closed c1566tlr_closed
theorem c1566trl_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566trl.values = true := by
  decide +kernel
theorem c1566trr_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566trr.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1566trl c1566trr (by decide +kernel) c1566trl_closed c1566trr_closed
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 2) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 10244991297
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2c03b3f2f0c83f23fcbccdc3c4ccdf330030f0c0ccc03c4c32
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 10251391297
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd3333ccc00c0c30f0c00f1
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fff2003b00e0fcb3f200c8c32f0c8ff2
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 10260991297
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03b00f30c83f200380f10337c3000c0c303330ccd
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 10267391297
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30c83f2c0380f100c3c303330ccd
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 10276991297
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f103370cd3333ccc00c0c30f0c00f1
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc803ec0fb3f230cbc320fc8ff2
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 10280191297
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccdc3c4c0d0337ccc30c7c3000c0c3033300f1
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3fb00f00fb03e03fb3f23fcbc32c0c8c320fcbff2
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 10283391297
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fff2c0fb3f2f0c83f23fcbccdc3c4ccdf330030f0c0ccc03c4c32
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 10292991297
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ccd3330fcc03c43f03fc0cf000c3c30f3c3ff0
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf0ffb3fec03f03e03f8f323f34c320fcb0fe
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 10296191297
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff133340f133c43f1ffc0ccc00c3c30f3c0fcc
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3fec03f0cfc0fb0fe30c8f320fc83fe
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 10241799297
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc320fc80f100c3c303330ccd
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 10305815297
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f00f30c83f2000cccc03c400c00c3c300c30ccd
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 10369815297
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c03cccd30c83f233300f100c3c300c3000d
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 10497815297
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcc030c333033000c0c30f0c0f30
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3c3f2333403230c80c3
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 10625815297
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fcc3c3f23334c32030c30c333033000c3c30fcc00f1
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 10753815297
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f300f1ffc030c3330cf0f3c033000c3c30fcc0ff0
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf0f0f00fcc3cf320fc8c320f34fcd0cc80c3
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 10817815297
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03f30f0c0c3f2000c0c33334ccc03c7f3000c3c300c30c32
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 10945815297
noncomputable def c1583tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16ae9fa7a801e20003ac016a807a7a80001aee2c72aaa807a7a8aaaba7e9ea00038f4f914000efd3e452aaa800050c00000000602aa48000180000e000e45000003b8b1c
noncomputable def c1583tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb554000f494003801dc450000000ca040003f4f2815554000f49416a800057405aa01e95d2aaae9fa53c01e3a7ebac2aaa807a53c0001a7e9f6016ae9fa574
noncomputable def c1583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346975920) c1583tll c1583tlr
noncomputable def c1583trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bf4c8ca5554000120c003800c8ca00000194e0800069e5382000e3d323295553f4fd55b554fd3f556d550f4fd55000efd771155550f4fd55002c3d3f55400b3f4fd55
noncomputable def c1583trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5554fd3ebaed553f4faebb554000ebad5550f4faebb5543d3ebac00b0f5dae3002cfd76b8c07969fa63f01e4000183c079007a63f002c0076b8d5550003aeb
noncomputable def c1583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115193468035) c1583trl c1583trr
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955636805) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3f5d1eba00774fd007a7e9e3d3c0018000), (unpackWindows 7 3 5 0x5816ad555b554aaa80038000), c1583t⟩
theorem c1583tll_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tll.values = true := by
  decide +kernel
theorem c1583tlr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tlr.values = true := by
  decide +kernel
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346975920) c1583tll c1583tlr (by decide +kernel) c1583tll_closed c1583tlr_closed
theorem c1583trl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583trl.values = true := by
  decide +kernel
theorem c1583trr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583trr.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115193468035) c1583trl c1583trr (by decide +kernel) c1583trl_closed c1583trr_closed
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955636805) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 11265815297
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ccc3f300f10fc3ff000c3c30f3c030c
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0fcf00fc33c3f23f34c323cc80f3
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 11329815297
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13330fcc03c7ff000c3c30f3c030c
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf0fcf00fc33c3f23f34c323cc80f3
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 11393815297
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc320fc80f333300f100c3c300c30ccd
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 11457815297
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3330fcc03c7ff000c3c30f3c030c
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33c0f330c8f320fc83f3
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
