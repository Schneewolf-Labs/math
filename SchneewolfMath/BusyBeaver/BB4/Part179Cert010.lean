import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part179
noncomputable def c1456M : Machine 4 := unpackMachine4 436597457
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03f008c3df0f4c3ef0c4cfcf3f3c3c00c0c3c03f00f1
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 563317457
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc0303c403003f0c3d
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 10867317457
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f33f803e30fbc0330f40f10fc40fc00c00f00ff0cfd
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 23667317457
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4c3d33f43fc00c03f003f00f1
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0303f8cfe3ff8c3f
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 10995317457
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f30f8cfdf3f7c3e30f7cfc03c40fc00c3c3033f3c3d
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 23795317457
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc3330f8cfdf3f4cfe03c4ffcfff00fc00c3c300ff0c3d
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 25075317457
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4c3df0f4cfd33f0ffc00c3c3003f00f1
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30fbc330fcccff
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 820597457
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f7c0230fbc3103c4cfc00c00fcf3f0c3d
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 884597457
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfc3df008c3ef3f00f100c00fc33f0c3d
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 2483317457
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4ffcfff00f133f3cfc00c303003f03fc
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3fbc33f3f4c3e30f7c3d33f7c3e
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 15283317457
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc3330f8cfdf3f4cfe03c4ffcfff00fc00c3c300ff0c3d
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 5107317457
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f03e30fbc3303c4c3d00c0cf003f03fd
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 8947317457
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3f3c00c033c3cf00fc
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cc3ef3c4c3df0f7c3e
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 11507317457
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833e3cf4cfd3ff40f10fc40fc00c00f00ff0c3d
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc3333f8ffefccfc0f
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 24307317457
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0fc4c3d33f43fc00c03f003f00f1
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3ffc3333f83fe3ffbc3f
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 1332477457
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f7c0230f8c3100c003c03f00f1
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 1332637457
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f7c0230f8c3100c003c03f00f1
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 1333117457
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30c40f1c3c40fc00c3c3000f30fc
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff3f7c3230fb0cf
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 1334077457
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccfdf0c8c3e30c40f100c003c03f0c3d
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 1334237457
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cc3e33f7c3233f8c3103c40fc00c003c0ff0c3d
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 5875357457
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f4cfcf3f00fc00c0c30c3f00f1
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cf3fcfff300cc3f3cfcc00f
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 9013597457
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33c8c3ef03c0f100c00fc0cc4c3d
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 10291677457
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0c08c3e03c403003f0c3d
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 10293277457
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f7c3d3fc4c3d3cf4cf13ff00f133f003003c00fc0ff03f1
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cffffbcfe3ff80cffcf833e3cf8c3efff4332f0f8cfe
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 10293437457
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff7f3df0f4f3d33f43f13ff00f133f003003c00fc0ff0c3d
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cffffbcfe3ff80cffcf833e3cf8c3e33c8ff2f0f8cfe
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 11699357457
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f830303c403003f0c3d
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 12275357457
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf4c3d3ff00f1f0f4ff003f0f3000c0c3033c0cfc
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fcc30f033cf3e00cfffdf3f43fd30f8333
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 14132477457
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3ef0f7c0203ffc3103c7c3c00c0c3c03f0c3d
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 14132637457
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ef0f7c02f0f80f1f3f3c3103f003030f3c3c33f0c3d
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 14132797457
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7cfcf0c40f1f0f00fc00c3c3030f0cfc
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff3f7c0230f80ff
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 14133117457
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cfcf0c40f1f0f00fc00c3c3030f0cfc
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30f80ff33f7cfdf0c8cff
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 14134077457
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c4c3d03f0cfc00c0c3cf0f3cfc
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3f7c3230f8cff
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 14134237457
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4c3d3ff3ffcf0c4cfcf3f3c3c00c0c3c03f03fc
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffccfef3fbc3233f7cfd30f80ff
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 18419357457
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c4c3e
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 18483357457
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c00fc03c4c3e
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 18675357457
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cfdf3f40f100c3c3003f0c3d
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 19123357457
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c3d33f7cfd3ff3ffc00c00fc0ff00f1
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3fbc3330fccff
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 23091517457
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f08c3e03c403003f0c3d
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 23093117457
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f40f10fc4c3d33f03fc00c03f003f0ffc
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffe03fccff30f8cfe3ff7ffd0fc83fe
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 24435357457
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f0c3d
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 25075357457
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fcfffd30f80fff0f40f130f4cfc00c00fc3ff3cfd
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 2612373497
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf1300c40cfc333f000f1003f03330cccc33030000c0303000cc0c0fc
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03c333ecccfb300f0c0f8cccdcc008c0cd3003400cd03337303e
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 2612493497
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc70f10fc70313ff3ffc03c43fc03f30fc33c003003c30f0f3c33fc
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf303cccf33fb03e30fbcfe3008fcdff343cdffc700dcf3403e
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 2612533497
noncomputable def c1499tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc003300ccc03c30000c03030cc0c33c30
noncomputable def c1499tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f33cf0003f330f00fcc33f300c3c03cf0
noncomputable def c1499tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c1499tlll c1499tllr
noncomputable def c1499tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c4cf31003c4cc31333f0c3fc300c4c331
noncomputable def c1499tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30334cf0d00334cc0d333c4c3f130034c30d
noncomputable def c1499tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1499tlrl c1499tlrr
noncomputable def c1499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1499tll c1499tlr
noncomputable def c1499trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30b3302cfc0b30023333403cd30f373c02
noncomputable def c1499trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf83c3ecf0fb303eccf08c03e0c0f8cc3e
noncomputable def c1499trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c1499trll c1499trlr
noncomputable def c1499trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf33f3f0fcc33f330fcf03c330f0fc3f300fcf3f8300fcfcfb333e33cf83f3ecc3f83c0f
noncomputable def c1499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1499trl c1499trr
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1499t⟩
theorem c1499tlll_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlll.values = true := by
  decide +kernel
theorem c1499tllr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tllr.values = true := by
  decide +kernel
theorem c1499tll_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c1499tlll c1499tllr (by decide +kernel) c1499tlll_closed c1499tllr_closed
theorem c1499tlrl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlrl.values = true := by
  decide +kernel
theorem c1499tlrr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlrr.values = true := by
  decide +kernel
theorem c1499tlr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1499tlrl c1499tlrr (by decide +kernel) c1499tlrl_closed c1499tlrr_closed
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1499tll c1499tlr (by decide +kernel) c1499tll_closed c1499tlr_closed
theorem c1499trll_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trll.values = true := by
  decide +kernel
theorem c1499trlr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trlr.values = true := by
  decide +kernel
theorem c1499trl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c1499trll c1499trlr (by decide +kernel) c1499trll_closed c1499trlr_closed
theorem c1499trr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499trr.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1499trl c1499trr (by decide +kernel) c1499trl_closed c1499trr_closed
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 2612573497
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c031003c4f0fcfc3f0c031fc3c000fc000c030f03c3c030fc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c303e0c03cf00fcc008c03e0cff4f3fdfcff7c03e
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 2612989497
noncomputable def c1501tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc00fc0fc33f03fc30f033c3c3000c0c3003c3cf0
noncomputable def c1501tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc700d0fc73f13fc703103c4ffc0ff33fcfff30f1
noncomputable def c1501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1501tll c1501tlr
noncomputable def c1501trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c3e00c8c3200fb3cd3f37ccdc334ccd0f37fcd
noncomputable def c1501trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf303cccff33f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c1501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1501trl c1501trr
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1501t⟩
theorem c1501tll_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tll.values = true := by
  decide +kernel
theorem c1501tlr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tlr.values = true := by
  decide +kernel
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1501tll c1501tlr (by decide +kernel) c1501tll_closed c1501tlr_closed
theorem c1501trl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501trl.values = true := by
  decide +kernel
theorem c1501trr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501trr.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1501trl c1501trr (by decide +kernel) c1501trl_closed c1501trr_closed
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 2613021497
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x598e318d0016748d22e1b9980038d0016601c63400598e348b800000000602c53800018000000025a50059c6348b8
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x118d1c54000468e281036c01d1c540000003281016748c6340059c6918d0036c0000a0400051ca281
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24098576592) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a3a3b364002d231a4d000b1a469340028e31a4d6d8a000e874000468e535037201c6934002c631a4d
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a0002c9c002c6349ba000b48d26e80dc80749ba6d8a0000e08002800048e000b1a3a6a80028e349ba
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1759725413) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86198037) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa46918d071a00748d2348c63188e3100e31a380018000), (unpackWindows 6 3 5 0xdc81b6001adb140028000), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24098576592) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1759725413) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86198037) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 2613029497
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc33cf00cfc0f3f03fcc00cf0000c0f0303ccc03cf0
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf334cf0d0c33730cd00fc4c00d00ff0c031003c4c30d
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf320fccb30320f0cb3c320ff373fcd00f34c3cd03f343032
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c3cfe0c03c30cf03cf8cf3e0c0f8033e30cf830fe
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 2613037497
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3cc3e3334c32303f03103c40fc00c3c30c3f30f1
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 2613093497
noncomputable def c1505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff0ffc00fcf3c03f000c3c3033c33f0
noncomputable def c1505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7031cff0ffcfff00f1
noncomputable def c1505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1505tll c1505tlr
noncomputable def c1505trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1505trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe33fbcfe3ff8c0f
noncomputable def c1505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1505trl c1505trr
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1505t⟩
theorem c1505tll_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tll.values = true := by
  decide +kernel
theorem c1505tlr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tlr.values = true := by
  decide +kernel
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1505tll c1505tlr (by decide +kernel) c1505tll_closed c1505tlr_closed
theorem c1505trl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505trl.values = true := by
  decide +kernel
theorem c1505trr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505trr.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1505trl c1505trr (by decide +kernel) c1505trl_closed c1505trr_closed
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 2613101497
noncomputable def c1506tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03fccff0ffcc3f0cfc00c3c3003f3cfc
noncomputable def c1506tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc7cf103c70f133c43f1
noncomputable def c1506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1506tll c1506tlr
noncomputable def c1506trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3efff4c3230fb3fd33f7cfd0ff4ffd
noncomputable def c1506trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ff3f8ffefffbc0f
noncomputable def c1506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1506trl c1506trr
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1506t⟩
theorem c1506tll_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tll.values = true := by
  decide +kernel
theorem c1506tlr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tlr.values = true := by
  decide +kernel
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1506tll c1506tlr (by decide +kernel) c1506tll_closed c1506tlr_closed
theorem c1506trl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trl.values = true := by
  decide +kernel
theorem c1506trr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506trr.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1506trl c1506trr (by decide +kernel) c1506trl_closed c1506trr_closed
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 3125445497
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3230fbc03c0c40f100c00fcc3f30f1
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 2613973497
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1333f0c031003c400fc303f03330000c00330cccc00cfc
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcccf8300fcc03c303ecc0f8cccd303340ccdcc0c8333e
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 2614093497
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f100ff303fc300c400fcc03f033f0000c30030ccfc0c0fc
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300f0c33f303e303f8300f33f373032300340fcdc3f34303e
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 2614117497
noncomputable def c1510tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff0cffcf3ff00ffc003f300fcc3ff0f3f00cfc333f030fc0003000fc303f0f0fc3f3f0
noncomputable def c1510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd3ffc7fff10ffc4cff1f3fc73ff103fc400f1c03c400313fff3fffc300c70ff1
noncomputable def c1510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1510tll c1510tlr
noncomputable def c1510trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303f800fec03fb3032fff3430320c0fb3fcdf3f343fcdc3f34c0cdf03340fcd33f34ffcd
noncomputable def c1510trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff0f3f03cf30f3c33cf0c03c000fc003cf3fe0cffb33fefcff803cf
noncomputable def c1510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1510trl c1510trr
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1510t⟩
theorem c1510tll_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tll.values = true := by
  decide +kernel
theorem c1510tlr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tlr.values = true := by
  decide +kernel
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1510tll c1510tlr (by decide +kernel) c1510tll_closed c1510tlr_closed
theorem c1510trl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510trl.values = true := by
  decide +kernel
theorem c1510trr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510trr.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1510trl c1510trr (by decide +kernel) c1510trl_closed c1510trr_closed
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 2614133497
noncomputable def c1511tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c1511tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfc003f0c0fc033f03ff0cfcc033f0ccfc33ff0
noncomputable def c1511tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c1511tlll c1511tllr
noncomputable def c1511tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf1003c4c0f1033c4c33133ff0c031330c4cf31
noncomputable def c1511tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd00334c0cd03334c30d33fc4c00d33034cf0d
noncomputable def c1511tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1511tlrl c1511tlrr
noncomputable def c1511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1511tll c1511tlr
noncomputable def c1511trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cfccb30f2cf3cb3c3203f34cfcdcc0cb3332
noncomputable def c1511trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fecccf83f3ecfcfb3c3e0c0fb303e0f0f8333e
noncomputable def c1511trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1511trll c1511trlr
noncomputable def c1511trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcfff8300fcc03f33fe333fb3cfe30ff8cffe
noncomputable def c1511trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f3ccfccf3f3f0f0cc3f330f0fc3f30cf
noncomputable def c1511trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c1511trrl c1511trrr
noncomputable def c1511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c1511trl c1511trr
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1511t⟩
theorem c1511tlll_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlll.values = true := by
  decide +kernel
theorem c1511tllr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tllr.values = true := by
  decide +kernel
theorem c1511tll_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c1511tlll c1511tllr (by decide +kernel) c1511tlll_closed c1511tllr_closed
theorem c1511tlrl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlrl.values = true := by
  decide +kernel
theorem c1511tlrr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlrr.values = true := by
  decide +kernel
theorem c1511tlr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1511tlrl c1511tlrr (by decide +kernel) c1511tlrl_closed c1511tlrr_closed
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1511tll c1511tlr (by decide +kernel) c1511tll_closed c1511tlr_closed
theorem c1511trll_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trll.values = true := by
  decide +kernel
theorem c1511trlr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trlr.values = true := by
  decide +kernel
theorem c1511trl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1511trll c1511trlr (by decide +kernel) c1511trll_closed c1511trlr_closed
theorem c1511trrl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trrl.values = true := by
  decide +kernel
theorem c1511trrr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trrr.values = true := by
  decide +kernel
theorem c1511trr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c1511trrl c1511trrr (by decide +kernel) c1511trrl_closed c1511trrr_closed
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c1511trl c1511trr (by decide +kernel) c1511trl_closed c1511trr_closed
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 2614197497
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3f300f0cf3cc0fecc0c8303e0c03c0ffd003c4c0fd003f000300cfc333f0300c4cffd
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 2614293497
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f303103c70fc00c303003f0cfc
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303fc0f033cc3ef3c400d30cbc3e
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 4275845497
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c003303cc3ef3c7002f0fb0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 3892213497
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f30fb302c308f3e03340fc03c433000c0c303cc3002
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 3892229497
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f30fb302c308f3ec0080f10334f3000c0c3003f0302
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 3892309497
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cf3e303f3c2c3083c230fb00203c40fd3cc003030c033003f3302
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 3892493497
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccfe303f03e300803e30f83cd03c43f103f003003c0cf00ff3002
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 3892533497
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc08f02c0083f10f34c020ff0ff003f00f000c033033c00f1
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303f3fe3ff8f0fc3fb33e3cfb03ecf0803e30f8cfe
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 3892573497
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0ff00f10fc40fc33f0cf000c00f0f3c3cfc
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f333fc3e33f8c0f00fb03ec008c02f008c3e
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 4276645497
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e300c0f100c003c03f3002
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 4916645497
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30f8c3303c403003f3002
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 3892989497
noncomputable def c1523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff003f03f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c1523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1fff00f10ff33fc3ff30f1
noncomputable def c1523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1523tll c1523tlr
noncomputable def c1523trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec3f803ec0f8c3e3f37fcdc3343cdcf37032
noncomputable def c1523trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3ffbffef3f83fecff8c0f
noncomputable def c1523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1523trl c1523trr
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tll_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tll.values = true := by
  decide +kernel
theorem c1523tlr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tlr.values = true := by
  decide +kernel
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1523tll c1523tlr (by decide +kernel) c1523tll_closed c1523tlr_closed
theorem c1523trl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523trl.values = true := by
  decide +kernel
theorem c1523trr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523trr.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1523trl c1523trr (by decide +kernel) c1523trl_closed c1523trr_closed
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 3893029497
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc4c0cd00ff03ff0003f000f13f3c00cf00f3c030f0000c330303c3c033f0
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf0f3f8cf3e0c3f8300f0c0f80f32300f8c0320cf340fcd0ccc80f3e
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 3893093497
noncomputable def c1525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f0ff0ffc00fcf3c03f000c0c3033c33f0
noncomputable def c1525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cff0ffcfff30f1
noncomputable def c1525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1525tll c1525tlr
noncomputable def c1525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0cb03e30f8ffdc3f43fdcff7ffd
noncomputable def c1525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffef3fb3fe3ff8c0f
noncomputable def c1525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1525trl c1525trr
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525tll_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tll.values = true := by
  decide +kernel
theorem c1525tlr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tlr.values = true := by
  decide +kernel
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1525tll c1525tlr (by decide +kernel) c1525tll_closed c1525tlr_closed
theorem c1525trl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525trl.values = true := by
  decide +kernel
theorem c1525trr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525trr.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1525trl c1525trr (by decide +kernel) c1525trl_closed c1525trr_closed
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 3893101497
noncomputable def c1526tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc00fcc3f3cf000c0c3033c0ff0
noncomputable def c1526tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f13ff3ffc03c43f1
noncomputable def c1526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1526tll c1526tlr
noncomputable def c1526trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfec0f8c3ec3fbffd0ff73fd3ff7032
noncomputable def c1526trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cc0fcff8ffefff8ccf
noncomputable def c1526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1526trl c1526trr
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526tll_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tll.values = true := by
  decide +kernel
theorem c1526tlr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tlr.values = true := by
  decide +kernel
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1526tll c1526tlr (by decide +kernel) c1526tll_closed c1526tlr_closed
theorem c1526trl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526trl.values = true := by
  decide +kernel
theorem c1526trr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526trr.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1526trl c1526trr (by decide +kernel) c1526trl_closed c1526trr_closed
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 3893109497
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00f1c3c70fc00c0c3003f0cfc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e303cff2c0c83f2cfcbff2
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 3893773497
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f03230f80f100c0cf003f03cd
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 3893813497
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3cf8c0fcfcb332c3c8c3e0f340fc03c4cf000c03303fc3032
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 3893853497
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc0c8ffdfff4c3e03c4cfcf3f3cf000c0cf003f03fd
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 3894093497
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80f10fc43cd3fc00fc00c0cf00fc03fc
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffe303cccf33f83fec0f8c3ec3fb3fe
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 3894133497
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c0c83f10f373320ff0ff003f0cf000c03300fc00f1
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf303f3fe3ff8f0f33f8f3ec3f8c3e3fcb03eccf83fe
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 3894173497
noncomputable def c1533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3ff003f03f000c0cf0f3c0ff0
noncomputable def c1533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff40f10ff0ffcfff03f1
noncomputable def c1533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1533tll c1533tlr
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ffff8c0f333f3fe33f83fe30f8cf2f3cb03ec3f8ffe
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533tll_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tll.values = true := by
  decide +kernel
theorem c1533tlr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tlr.values = true := by
  decide +kernel
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1533tll c1533tlr (by decide +kernel) c1533tll_closed c1533tlr_closed
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 4278245497
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e330c0f100c033c03f3032
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 5300485497
noncomputable def c1535tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fcf0ff300fc00ff303fc303c3c0f0000c000f0c03c000fc
noncomputable def c1535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc700f100fc703f1000c70031ccff0f3fcfcff000f1
noncomputable def c1535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1535tll c1535tlr
noncomputable def c1535trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fb003e0c0f830fefcfc430020cfc733f13cfc4003e
noncomputable def c1535trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c30cfcc33cf0cf3003fc00ffc3fb00033000c300f
noncomputable def c1535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1535trl c1535trr
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1535t⟩
theorem c1535tll_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tll.values = true := by
  decide +kernel
theorem c1535tlr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tlr.values = true := by
  decide +kernel
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1535tll c1535tlr (by decide +kernel) c1535tll_closed c1535tlr_closed
theorem c1535trl_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trl.values = true := by
  decide +kernel
theorem c1535trr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535trr.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1535trl c1535trr (by decide +kernel) c1535trl_closed c1535trr_closed
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 2) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 5302085497
noncomputable def c1536tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffcf3ff300fc03ff30ffc30fc3c3f0000c003f0c0fc000fc
noncomputable def c1536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc700f103fc70ff1000c70031cfff0fffcffff000f1
noncomputable def c1536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1536tll c1536tlr
noncomputable def c1536trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fe3cff800fec03f833fefffc430320ffc73ff13ffc4303e
noncomputable def c1536trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cf0c03cc0cf0000cc003c003fc0cf
noncomputable def c1536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1536trl c1536trr
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1536t⟩
theorem c1536tll_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tll.values = true := by
  decide +kernel
theorem c1536tlr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tlr.values = true := by
  decide +kernel
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1536tll c1536tlr (by decide +kernel) c1536tll_closed c1536tlr_closed
theorem c1536trl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536trl.values = true := by
  decide +kernel
theorem c1536trr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536trr.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1536trl c1536trr (by decide +kernel) c1536trl_closed c1536trr_closed
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 5364165497
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303cc3ef3c4002f0fb0f1f3f00f1c3f0030c0c00fc33f0cf1
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 5364485497
noncomputable def c1538tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb8c356380fa0006b227d100000c08002800058e000b6c3563800061ab7940000000ca04000630d180000000006000005b0d1800000002de5000061a3281
noncomputable def c1538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfa4216c5203e9685b149f4a42d0b4a001e035b1480fa1a16c527d290842d29f4a5a10b4a00016c61af9f4a00d0b4a7d286842d29f4a1ad0b4a
noncomputable def c1538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28149438) c1538tll c1538tlr
noncomputable def c1538trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa525685a1880fa0000403a524035a18a9491a16862a525085a18a9495a1085aa5246b4216a9491a1085aa524001a16a94900d085aa525084216a94942d085a
noncomputable def c1538trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f4a1ad89637d290b6258df4a1a169637d29085a58df4a5a1696303e90b628dc0fa5b18a37001f6c368bc007e30da2f03e86b628ddf4a00d6963
noncomputable def c1538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013268527) c1538trl c1538trr
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2083359826) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5b1885b06b62d0b4216342c035a1681ad0b4210840d0800d0c61b6c340030000), (unpackWindows 4 3 5 0x7d2807d00078000), c1538t⟩
theorem c1538tll_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tll.values = true := by
  decide +kernel
theorem c1538tlr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tlr.values = true := by
  decide +kernel
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28149438) c1538tll c1538tlr (by decide +kernel) c1538tll_closed c1538tlr_closed
theorem c1538trl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trl.values = true := by
  decide +kernel
theorem c1538trr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trr.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013268527) c1538trl c1538trr (by decide +kernel) c1538trl_closed c1538trr_closed
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2083359826) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 5365765497
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f13ff3ffc03c70fc0ff30f000c00f003f33fc
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc00f00f303ccfef3f80323fc7ff130f8003
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 5366085497
noncomputable def c1540tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7addafa5080007aa203e4001ea88002deed58e000a0001638002d6ed58e8420001ea8a10400003820000000ca040005da32810000002de50000000018000015bb46000005eed180000176ade51f240000382
noncomputable def c1540tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f295ef7bc294217bdef0a5285ef7bc27ca55bdef0a50856f7bc294a15bdef0a1085ef7bc27ca47adef0a5081eb7bc294a07adef0a52800f5bc2842003d6f0a50800f5bc284207adef0a10856f7bc2
noncomputable def c1540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99579582) c1540tll c1540tlr
noncomputable def c1540trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x94a0001e15e10800078579420001e15c0f956f7937001f7bb64bc0f91eb793703e57bde4dc007800092f8420000207e508000081f8420000100c0f956f7bca001f7bdef280f95ef7bca03e4000100c007d6ed92f
noncomputable def c1540trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f295ef785f94217bde17e5285ef785f7ca55bde17e50856f785f94a15bde17e1085ef785f7ca47ade17e5081eb785f94a07ade17df2900f585f942003d617e52800f585f84207ade17e10856f785f
noncomputable def c1540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269891221599) c1540trl c1540trr
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2014272458) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbdef5bdcf5b80f5bddb5bb40038000), (unpackWindows 7 3 5 0xf9480f94a50942108400078000), c1540t⟩
theorem c1540tll_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tll.values = true := by
  decide +kernel
theorem c1540tlr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tlr.values = true := by
  decide +kernel
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99579582) c1540tll c1540tlr (by decide +kernel) c1540tll_closed c1540tlr_closed
theorem c1540trl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540trl.values = true := by
  decide +kernel
theorem c1540trr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540trr.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269891221599) c1540trl c1540trr (by decide +kernel) c1540trl_closed c1540trr_closed
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2014272458) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 5366245497
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7ffc03c43f1cff30fc0ff30f000c00f003f0ffc
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00f030f0c3303fcfe000cc3e00c803e33fb003
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 5620485497
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ec00c0f100c00fc30c7c02
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 5684485497
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cc00f0c03f00030c0f830fe3000c300200fc4c00200ff00030003c000fc003c4003e
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 5684645497
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00c00f0008c0200c00fc03c4c3e
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 5685445497
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f003f00cc3200c00fc03c4c3e
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 5685765497
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f30fb00303c403003f0c32
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 5686085497
noncomputable def c1547tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21070012aba739c004aaea0e70012aba000003556d80029aab48e000b5aad23800056b55b60001558ca0400055696940000000ca0400056ab180000000006000001aab18000000025a50002800048e
noncomputable def c1547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a001ab080d80255ac2841d5ad6ae9ce756b5aba839d5ad6ae9b0856b5aba841d2ad6ae9ce74ab5aba839d2ad6aea1070255aba739c0956aea0e70255aba6c200956ae9b084ab5aba
noncomputable def c1547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1857573431994) c1547tll c1547tlr
noncomputable def c1547trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x839c000252db08000675703615ad60bc0d800d582f03612ad60bdce7000094b001a6aae09e107000091b001a000209c0d856b5ac203612ad6b08006d6b5ac203600000c0c006d6ab827
noncomputable def c1547trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x841d5ad5d5db0856b5757739d5ad5d5e1074ab57576c212ad5d5e0e756b5757739d2ad5d5e10702557576c200955d5dce70255757839c0049d5e1070012757839c0955d5e0e74ab5757
noncomputable def c1547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986154014551) c1547trl c1547trr
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1823169218) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56b5956a095406a8012ad566aac0030000), (unpackWindows 7 3 5 0xd8400d8420e839ce7380068000), c1547t⟩
theorem c1547tll_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tll.values = true := by
  decide +kernel
theorem c1547tlr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tlr.values = true := by
  decide +kernel
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1857573431994) c1547tll c1547tlr (by decide +kernel) c1547tll_closed c1547tlr_closed
theorem c1547trl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547trl.values = true := by
  decide +kernel
theorem c1547trr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547trr.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986154014551) c1547trl c1547trr (by decide +kernel) c1547trl_closed c1547trr_closed
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1823169218) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 5686245497
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3230f8f3e00c8c3200c00fc03c4332
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf303c30f3c3f0c30c0f303030c00f
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 5940485497
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0230fb03330c40f100c00fcc3f30f1
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 5942085497
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303c03330f8cfec0cf0f130c40f10ff003003f30fccff3c32
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 6324485497
noncomputable def c1551tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030803f10cc083f02003f003fc000c000f0033c000f1
noncomputable def c1551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fe030f83c3e00cf8cfc2333083cc230f08303e
noncomputable def c1551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1551tll c1551tlr
noncomputable def c1551trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf0f3333ccf00f3330cf0333c00ccc033c30ccc333
noncomputable def c1551trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf30c3ccf0f0c33ccc0fc3fccc00f0c03c3c0f
noncomputable def c1551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c1551trl c1551trr
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15614) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1551t⟩
theorem c1551tll_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tll.values = true := by
  decide +kernel
theorem c1551tlr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tlr.values = true := by
  decide +kernel
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1551tll c1551tlr (by decide +kernel) c1551tll_closed c1551tlr_closed
theorem c1551trl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551trl.values = true := by
  decide +kernel
theorem c1551trr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551trr.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c1551trl c1551trr (by decide +kernel) c1551trl_closed c1551trr_closed
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15614) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 6324645497
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0f08fc230f80c200c00fc03c4cc2
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fcfccc0f0c3f0f30ccf33303cc3f3
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 6324965497
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40f23ff3ffc03c70fc0ff3c3c00c0c3c03f33fc
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0cf00f303fcfe00ccc3e33cbcf233fb033
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 6326085497
noncomputable def c1554tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x739c03d6aea0e700f5aba000003d56d80029eab48e000b5aad23800056b55b60001558ca0400055696940000000ca0400056ab180000000006000001eab18000000025a50002800048e
noncomputable def c1554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3615ad6b09ce70007aca03607ad6b09b0856b5aba001a001eb08006d6b5ac2839d5ad6ae9b081eb5aba739d5ad6aea0e71eb5aba6c2003d6ae9ce71eb5aba841c7ad6aea10756b5aba
noncomputable def c1554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269622786746) c1554tll c1554tlr
noncomputable def c1554trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3615ad60bdce70007757036003d60bc0069eab827001b5aae09c0d81eb582f841c000247dce7000091f839c000247dce90000383841c001eb280d8000038383a40000e0c0068000827
noncomputable def c1554trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x841d5ad5d5db0856b5757739d5ad5d5e1071eb57576c207ad5d5e0e756b5757739c7ad5d5e10700f57576c2003d5d5dce700f5757841c001dd5db080007757839c03d5d5e0e71eb5757
noncomputable def c1554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261031876439) c1554trl c1554trr
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261031877322) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x15ad4f5a80f5ad567aac0038000), (unpackWindows 7 3 5 0xd8400d8420e839ce7380068000), c1554t⟩
theorem c1554tll_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tll.values = true := by
  decide +kernel
theorem c1554tlr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tlr.values = true := by
  decide +kernel
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269622786746) c1554tll c1554tlr (by decide +kernel) c1554tll_closed c1554tlr_closed
theorem c1554trl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554trl.values = true := by
  decide +kernel
theorem c1554trr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554trr.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261031876439) c1554trl c1554trr (by decide +kernel) c1554trl_closed c1554trr_closed
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261031877322) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 6326245497
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003f0330fccc0f30f8cf20fc80f100c00fc03c8033
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 8435269497
noncomputable def c1556tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf003c30f3c3c03c3cf000c3c30fcc3ff0
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f13337ccd0ff3ffc03f0cfcf3f00f1
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1556tll c1556tlr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33fcf8cfe30f833e3cf8ffe
noncomputable def c1556trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1556t⟩
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tll.values = true := by
  decide +kernel
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tlr.values = true := by
  decide +kernel
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556trl.values = true := by
  decide +kernel
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556trr.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 8435349497
noncomputable def c1557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3c3c0cf003c00c3c300fc0c3c
noncomputable def c1557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4ffc03f3cfc0ff3ffc
noncomputable def c1557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1557tll c1557tlr
noncomputable def c1557trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0ccffe30f8cfe0ffbffe
noncomputable def c1557trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3fcfff3303cccf
noncomputable def c1557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1557trl c1557trr
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1557t⟩
theorem c1557tll_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tll.values = true := by
  decide +kernel
theorem c1557tlr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tlr.values = true := by
  decide +kernel
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1557tll c1557tlr (by decide +kernel) c1557tll_closed c1557tlr_closed
theorem c1557trl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557trl.values = true := by
  decide +kernel
theorem c1557trr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557trr.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1557trl c1557trr (by decide +kernel) c1557trl_closed c1557trr_closed
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 8500485497
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303fc3ef008c3e30cfc3133f3cfcf0f003000f0c3c03f00f1
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 8500645497
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc33f008c3ef0cc0fcf0c4c3c00c003cf0f00f1
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 8564485497
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e30cc0f100c003c03f3c02
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 8564645497
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e30cc0f100c003c03f3c02
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 8566085497
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff033c3cf0c3c00c003cf0f3f3c
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f33cfcf3f03fcfe30cfc3ef0c8c3e33fbc33
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 8566245497
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc03c7f3c03f0cfcf0f033c00c003c30f0f3c
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccff0cccf330fbc3e30cfcf3
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 9013021497
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03f003103c7cf000c3c30fcc3ff0
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf3e303cf323334fcd30c8c3e
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 9587293497
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fd30fbc0303f00f100c0c3030f003d
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 10227293497
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d03c4cfcf3f003df0f3cf030f3c3000c0c3033c00fc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303cc3ef0cfc0f3ff7cfd0ff40fd3cf7f3d33f7ffd
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part179
