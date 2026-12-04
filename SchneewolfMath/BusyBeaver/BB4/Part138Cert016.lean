import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c1399M : Machine 4 := unpackMachine4 392667437
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c0ce300c3320f34032003800d00040c100f003030c0cf00cf00cd
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 395867437
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc300380320cc80ce033433c0304cf000c0c3000f03cd
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 424667437
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30340cd0304f3c30070c10cf003cc0f0cf000c0c30f3c333c
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c3fb03e03f8c033cc8332ccc8fcd0f373cdc0c803e
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 427867437
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3337ccd0304f3cfcf30c10cf0c3cf0f0cf000c3c30f3c333c
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc303fb03e30fb0fe3cc8332ccc8c323f37fcdf0cbf32
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 1666275437
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f34332330c33c0304cf000c0c3000f00cd
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 395939437
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f4c3df0f40c1fcf3c01c30733cc0f033cf3c003030c0cf000f0f3c
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc03330cc0e3ccbf32f038332fff7032cff4cfdf3f43fd3ff7332
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 427939437
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0cf3c010304c3c00c3c3033c3c3c
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330fc3ef00c332f3f43fdf0c8c3e
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 392747437
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f703d33f40c1fcf3001c30733cf0f033cf3c0030f0c0cf030f0f3c
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc3333bf32f03bccecccbc320ccbffdcff4ffd30c8f32
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 395947437
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd0304f3cfcf30c10cf003cc0f0cf000c0c30f3c333c
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3300ccc3333b00e303bcce3cc8332ccc80323ff7ffdc0cbf32
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 424747437
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0cf3c010304c3c00c3c3033c3c3c
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3f0f8cfef00c332f3f43fdf0c8c3e
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 427947437
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330ccfef00c3320ff7c32f0f8cfd0cf00c130f0030f0c0cf0f0f3cfd
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 1675843457
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38cc30304cc100c30300cf0332
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 2955843457
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cbcc100cb0c1f0040c13307001ccf0f3c30f003000f303c0cf0c01
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccc3f30cc03cc38f0ef00cc0e003b00e03c8332ccc8f32c3c830e
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 15755843457
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb03233040c1c307cc1300733c3cf303c00c003c0cf3c01
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30cc3f300f30e3c38cc3303800ec0380f2ccc8f32c3c830e
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 421467457
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337cc103370c1f0040c1330733c30f033c33c003030c3c30f3c0f3c
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f0fe330cf3e0cfb33e03fb03e3cc803e0cc83cdcf34fcdccc8c3e
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 421547457
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3307c010307c3c00c3c3033c033c
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c33e33f8c3ef3f43fd0ccbc3e
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 1707843457
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc0f3cfbcf20cfbf3e0cc8cc1f30433c00c30300304cf2
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 2987843457
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0040c1330433c00c0c3cf0f3001
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03330fc3e0cc8cf230f833e
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 11947843457
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000ccc3003c33233c80c100c033c330433e
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 15787843457
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc03330fc3e33c8c3e0cfbc320304cc10cf003030f3c3cf004332
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 24747843457
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf833233c8ff20304cc100c03300cf0fc1
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffff3f0f0cfc3f0fccff
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 1723843457
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c33e0cc80f2330ccc10cf00c1c3c0030c0c3330cfc0fc1
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 1672643477
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c13307cc13cf3f3c00c30300cf00c1
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffc38cc3f30c30efcc8cf2f3c8f0e
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 1685443477
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc304033200304f33cfccf0f0c100cf0fc3cff0f00c3c000c3c0300f0f0333c
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03cf0c3fcc3830c3fc30ff0f20cc3830f23cccbf3323c3c8f30e
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 1695043477
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3040cc1f3fc0033c00307c0f0f33c00330000c3c03003cc3c3f0
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3cff0f0f30cf00f0303c330e0fc3830f23ff0403320f3c830c3
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 1704643477
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f03cf3e33c833efcf8cc1f30433c00c30300304332
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 1717443477
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c33c03c03320c3c8333e033f000c1000c3c03000cf0f0c1
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 1727043477
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f0333c30f20ccf830c300304f0c1000c3c03000cf00332
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 2946243477
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f03ccf2f0c8332f00f0010307c3c00c0c3c0cf0c32
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 4226243477
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3070323cf3f3c0307c3c0cf303c00c003c30f333c
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc0f300fc03330ff3233cb332f0c83323ccbcf2
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 5506251477
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cdc3040cdfcf333c3cf00c1f0f303c30f3c3000c0c3000f033c
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc0ff00fcf2c00ccc3fccb3323ccbc32f334c320cc8cf2
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 5506259477
noncomputable def c1430tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c30f3c3c0cf003c00c0c30f0c303c
noncomputable def c1430tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700d03370c1fcf0001030400d
noncomputable def c1430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1430tll c1430tlr
noncomputable def c1430trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8c32f334032c0cbc32
noncomputable def c1430trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccc3f30cc0333cbcf2c00fc03
noncomputable def c1430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1430trl c1430trr
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1430t⟩
theorem c1430tll_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tll.values = true := by
  decide +kernel
theorem c1430tlr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tlr.values = true := by
  decide +kernel
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1430tll c1430tlr (by decide +kernel) c1430tll_closed c1430tlr_closed
theorem c1430trl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430trl.values = true := by
  decide +kernel
theorem c1430trr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430trr.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1430trl c1430trr (by decide +kernel) c1430trl_closed c1430trr_closed
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 5506291477
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1033433c3cf3f3c0cc0f3000c0c30f0c3f30
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f0c3330fc0ff3cb003f33433233cb303
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 5506299477
noncomputable def c1432tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033c3cc3f3000c0c30f0c003c
noncomputable def c1432tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33430d3c37f0d0034c0d00043010307c0d
noncomputable def c1432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1432tll c1432tlr
noncomputable def c1432trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00ff3233cbcf2f0c8332f33403230c8f32
noncomputable def c1432trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f330fcc3f03ff03f00f3033c0f0c3
noncomputable def c1432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1432trl c1432trr
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1432t⟩
theorem c1432tll_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tll.values = true := by
  decide +kernel
theorem c1432tlr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tlr.values = true := by
  decide +kernel
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1432tll c1432tlr (by decide +kernel) c1432tll_closed c1432tlr_closed
theorem c1432trl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432trl.values = true := by
  decide +kernel
theorem c1432trr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432trr.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1432trl c1432trr (by decide +kernel) c1432trl_closed c1432trr_closed
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 5506315477
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf33433c03040cd0cc0f3000c0c30f0c3f30
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ccc3f03c30fcc0c0c333cb0030c0f0c3
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 5506331477
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f433c0304c3c00c0c30f0c3c3c
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03330ccf2f3f7c320ccb003
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 5506355477
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fc00c33233c8cc333f40c103f7c3000c0c300cf3cfd
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 5506379477
noncomputable def c1436tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x23bf1823743d5c608dd24a3182374928b608dd23bc0aad683d5b608dd23bed823748ef018b5a24a0042d68928018b5a0001730f1c0000000c00000330f1c3d50084ca24a00aad68
noncomputable def c1436tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x15918b66a1a2442d9a86f910b66a18efc5fc634f5717f18d928c5fc6355910b66a1928b5fc63403dfc5f553d5b5fc63400317d73d0007d7100400137d73d00f2137d563bed7f18d
noncomputable def c1436tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50177) c1436tlll c1436tllr
noncomputable def c1436tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x288dfc5fbdbe3aad7ef558dfc5fbd563aad7ef688d8b5fbdbe362d7ef688eab5fbdbe47f19a85591fc66a1a247f19a86892ab66a1be462d9a85592ab66a1be4aad9a8558d8b5fbd
noncomputable def c1436tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xbe3aadbe0958dfc6f82563aadbe0a88d8b6f82be362dbe0a88eab6f82be342dbe0958d0b6f82a2342dbe0803c00d5320000c41c0800171070200f7d754c958d8b6f82
noncomputable def c1436tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 204245589949) c1436tlrl c1436tlrr
noncomputable def c1436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 174240523937) c1436tll c1436tlr
noncomputable def c1436trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x24a0021a4fa1a000610ef680018430077d7304cf54000a0f007003304e8680010238efc667648f57199d92928c66764a4a2d99d92be37f1be08f56d99d928efb667649528000803
noncomputable def c1436trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xbe462da1fd592ab687f56462da1fe8910b687fbe442da1fe8918b687fbe4213a1fd59084e87fa24213a1fe868002a633d5b5f917cf5717e45fbda000a98d5910b687f
noncomputable def c1436trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 65854235743) c1436trll c1436trlr
noncomputable def c1436trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x2875fc609bbddaad826d575fc609b55daad826e8758b609bbdd62d826e876ab609bbdd42d826d5750b609ba1d42d826e891fc687fbe4aada1fd591fc687fbe47f1a1fd5758b609b
noncomputable def c1436trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x928c5f931e3bf17e4c7928b5f931e4a137e4c78ef4df931e3bed7e4c792802a6ade4a0061ab78ef0186ade4a0041ab7a1a000aaaef68002aab8ef0106ade3bc0a9ab7
noncomputable def c1436trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 203842936987) c1436trrl c1436trrr
noncomputable def c1436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 174259398783) c1436trl c1436trr
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 174180822914) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 2 6 0x7f1aad62d42d02ac5fb5f4df0187d7213010008003000), (unpackWindows 11 2 6 0x8ef928be4a24564be3a235633d500f000), c1436t⟩
theorem c1436tlll_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tlll.values = true := by
  decide +kernel
theorem c1436tllr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tllr.values = true := by
  decide +kernel
theorem c1436tll_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50177) c1436tlll c1436tllr (by decide +kernel) c1436tlll_closed c1436tllr_closed
theorem c1436tlrl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tlrl.values = true := by
  decide +kernel
theorem c1436tlrr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tlrr.values = true := by
  decide +kernel
theorem c1436tlr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 204245589949) c1436tlrl c1436tlrr (by decide +kernel) c1436tlrl_closed c1436tlrr_closed
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 174240523937) c1436tll c1436tlr (by decide +kernel) c1436tll_closed c1436tlr_closed
theorem c1436trll_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trll.values = true := by
  decide +kernel
theorem c1436trlr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trlr.values = true := by
  decide +kernel
theorem c1436trl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 65854235743) c1436trll c1436trlr (by decide +kernel) c1436trll_closed c1436trlr_closed
theorem c1436trrl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trrl.values = true := by
  decide +kernel
theorem c1436trrr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trrr.values = true := by
  decide +kernel
theorem c1436trr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 203842936987) c1436trrl c1436trrr (by decide +kernel) c1436trrl_closed c1436trrr_closed
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 174259398783) c1436trl c1436trr (by decide +kernel) c1436trl_closed c1436trr_closed
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 174180822914) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 5506395477
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c03cf0003fc0030c30cf00f0c3c830fd00cc8033c000c0f030003040003
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 9346275477
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33400320000400c10c034f03cfc0f0003c000c030300c0f0033c
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf003fc00c30c30c3c8c0033c0cbf03200cc83003
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 9346291477
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00ccc30cc8c32f0c8cf2303433c0304c3c00c003cf0f3c0d
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 9346299477
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00040c10037c3c00c003c30f033c
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f300fc03330c33200c8c32f0c8cf2
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 9346315477
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d00c80c10034c0df0f033c00c003c30f0001
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccc3003cc0f000cc03f0c833233cbc03
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 9346331477
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc03330c332f3f7c3233cbc3d0304c3df0f0030f0c0c3c0cf0cfd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 9346379477
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cfc33fc8cc3f03c3323cf40fd0f040300cf00c130f4cf2
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 9346395477
noncomputable def c1444tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf033c3cf0c3c00c033000f3c3c
noncomputable def c1444tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbf3d00c833d0304c3df0f4f3d
noncomputable def c1444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1444tll c1444tlr
noncomputable def c1444trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cc03f00ccf20cc8f32fccbcf2
noncomputable def c1444trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333fc0f030ccc3f30ff0f
noncomputable def c1444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c1444trl c1444trr
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1444t⟩
theorem c1444tll_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tll.values = true := by
  decide +kernel
theorem c1444tlr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tlr.values = true := by
  decide +kernel
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1444tll c1444tlr (by decide +kernel) c1444tll_closed c1444tlr_closed
theorem c1444trl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444trl.values = true := by
  decide +kernel
theorem c1444trr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444trr.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c1444trl c1444trr (by decide +kernel) c1444trl_closed c1444trr_closed
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 10645443477
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00ccc3303833233cbc0e30c833c0304c3c00c003cf0f3c32
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 10655043477
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc803230cbc32f0f033c00c003c30f00c1
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccc3003cc0f000cc030038c0ef03bc03
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 10677443477
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c8c3e330c0c100c033c03f0332
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 10687043477
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8cc3f03c33200c033c0304cf2
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 11906243477
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccc3003cc0f0cc8cf200c033c0304003
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 14466251477
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304ccd3cf3f3c0307c3c0cf303c00c3c3030f333c
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc3ff3cbc03330cf32fcc833230cbc32ccc8cf2
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 14466259477
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdc30700d0004f3cfcf00c10cf0c3cf0f003c00c3c30c0f333c
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f330fcc3300ccf2f3cbc033cc8332ccc8c3200cb032f0cbf32
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 14466275477
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd03070c1033733c3cf3c3000c0c300cf3f3c
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0fccc3f30c03ffcc8cf20ccb3323ccbcf2
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 14466291477
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f0fccf2f334332f3cbf3c030433c00c3c303cf0ccd
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 14466299477
noncomputable def c1454tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x118a94e8d4046201ba352318806e8d40022a53a350000294c89c000000006023548000180000001b2270000494c89c
noncomputable def c1454tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32018c63693a3501188ece8d48c623b3a350008da4e8d40023253a350118c94e8d48c63253a350118da4e8d4
noncomputable def c1454tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411801667796) c1454tlll c1454tllr
noncomputable def c1454tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x494a5450022a529514118a94a5458c62a52951631a8003b25000125288040005a4a201046a000ec94000294a545
noncomputable def c1454tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x223b49516318da4a54500003b49514008da4a54504632529516318c94a54500016929514118da4a545
noncomputable def c1454tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2358551877) c1454tlrl c1454tlrr
noncomputable def c1454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43295233) c1454tll c1454tlr
noncomputable def c1454trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8a94aab20000a510e0800049443820022000eaca31880769558c623b495140088076955046201da5540000064382
noncomputable def c1454trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c63692aaea318c94aaba0463692aaea318a94aaba0023692aaca3188003aba0462a52aae8118c94aaba
noncomputable def c1454trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2358553266) c1454trll c1454trlr
noncomputable def c1454trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11aa94a72b000ea52984c003c94a613000f692984e31a800048f8c623b4aaea3188076aba046a000123c0038003613
noncomputable def c1454trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c6a000dd6e31a8ed272b8c6a01d9d2e31ada4a72b046b2529cae31ac94a72b046b6929cac11a8ed272b
noncomputable def c1454trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412338521899) c1454trrl c1454trrr
noncomputable def c1454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75311688378) c1454trl c1454trr
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75311686981) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d87695a4a9294a5280018000), (unpackWindows 6 3 5 0x231a82358c6208c40088000), c1454t⟩
theorem c1454tlll_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tlll.values = true := by
  decide +kernel
theorem c1454tllr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tllr.values = true := by
  decide +kernel
theorem c1454tll_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411801667796) c1454tlll c1454tllr (by decide +kernel) c1454tlll_closed c1454tllr_closed
theorem c1454tlrl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tlrl.values = true := by
  decide +kernel
theorem c1454tlrr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tlrr.values = true := by
  decide +kernel
theorem c1454tlr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2358551877) c1454tlrl c1454tlrr (by decide +kernel) c1454tlrl_closed c1454tlrr_closed
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43295233) c1454tll c1454tlr (by decide +kernel) c1454tll_closed c1454tlr_closed
theorem c1454trll_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trll.values = true := by
  decide +kernel
theorem c1454trlr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trlr.values = true := by
  decide +kernel
theorem c1454trl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2358553266) c1454trll c1454trlr (by decide +kernel) c1454trll_closed c1454trlr_closed
theorem c1454trrl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trrl.values = true := by
  decide +kernel
theorem c1454trrr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trrr.values = true := by
  decide +kernel
theorem c1454trr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412338521899) c1454trrl c1454trrr (by decide +kernel) c1454trrl_closed c1454trrr_closed
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75311688378) c1454trl c1454trr (by decide +kernel) c1454trl_closed c1454trr_closed
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75311686981) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 14466315477
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c334033c00304fff0fcfc03ff0fffc033f03c3c0fcf0ff0c00030fc0c00c30ffcc0f3f0
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfc0f3f0fcfcfc3f0f30cf03f0ccfc0f030c3c83cf23ff3433cd03f343fcd00cc830c3
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 14466331477
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc3f33cbc320ccbc0333f433c0304c3c00c3c30f0f3cfd
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 14466355477
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33233c8cc30304cfd00c3c300cf3cfd
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 15752643477
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc03330cc0e0cc8cf2f038c32f0040c10cf003030f3c3cc007c32
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 15755843477
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c320307f3cf0070c1ccf3c3c0cf303c00c003c30f0f3c
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f0ffc03f038c03330ccf2f3c8f320ccb332fcc8c0e
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 15765443477
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc03330cc0e0cc8cf2f038c32f0040c1f0f003000f0c3c0cf3c32
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 15771843477
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0040c100cbc3c00c003c30f033c
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f300fc03330cc0e0cc8cf2003bc0e
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 15775043477
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f000cc0ef038cc333c80c10cc8c0100c033cf00400e
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 15784643477
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3ef0f8cc3030433200c033cf004cf2
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 15787843477
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc3ff0f8cf230fbc03f0cbc010307c3c00c0c3c0cf0332
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 15791043477
noncomputable def c1465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc3ff0f8cf230fbc03f0cbc010307c3c00c0c3c0cf0332
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1465t⟩
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  decide +kernel
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 15797443477
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f0fcc3e0cc8cf2f0fbcfcf0040fc00c033c33f00c1
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 17026243477
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0fc33233cbc030cf00c100c0c3cf0f3c32
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 20872643477
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc03330ccf2f0c8332f0380c1f3f30010cf003030f3c3c33f0c32
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 20895043477
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef038cf20f043323fc8cfc3ff033c00c00f003f00c1
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfcfc300fffcefc3bcce330cc3f
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 20904643477
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fc3f33c8c3ef0fbc010304cfc00c033cf3f0332
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 20927043477
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbc3e0f0433233c83fc3ff033c00c03f033f00c1
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff330cfc3f3f8ffefffbc3f
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 22146251477
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdfcf00c1c30433cccf0c3c00c303cf0f0f3c
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f0ffcf2f00ccc33ccbf32f0c8332ccc8cf2
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 22146291477
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf2330cccd00c033c0304332
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 22146299477
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334f0dfc37c0d0034c0d0c340013cf3f3cf0f003000f0c3c0cf00c1
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcc3f0fff03f00cf03330fcf2fcc8cf20cc803230cbc323cc8c03
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 22146315477
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfccc3f0fc33f333433200c033c0304cf2
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 22146331477
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f0fccf2f0c8332f00c0c133f7c3c00c0c3c0cf3cfd
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 22146379477
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff330ccf23fc8fc33ff4cfd0ff40c100c033c0f04332
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 22146395477
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff3f0cff2330fc3f0cc8cfd3ff40c100c033c0f04cf2
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 23445443477
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccce330c33200c033c0304cf2
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 23455043477
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30fc303330fc3f03380f233c80c100c033c0cc8cce
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 23461443477
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f0ffcfe33c8cfef00c0c1f0cbc3c00c0c3c0cf0332
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 23477443477
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c8cfe330c0c100c033c0ff0332
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 23487043477
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff83f23fc8cfe030433200c03300cf0cf2
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f330c3c33f0ccff
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 24706243477
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330ccf23fc80c100c03300cf0332
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3f0fc3ffcffcff
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 1672643577
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330433c03070f000c3030ccc33f0
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303c30e3f0433203c8cc3
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 1679043577
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1cfc033c030733000c30300cc30f0
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0f0cfc3303c0c30cc80f20c38cc3
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 1685443577
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c30e0cc80f2330ccc10cf00c1c3c0030c0c3330cfc0fc1
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 1688643577
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330433c00040c1c3c33f000c3030ccc003c
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccc33f0cc0f0c38c0300c833203c8f03
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 1695043577
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330433c03070f000c3030ccc33f0
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303c0030cc80f20c38cc3
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 1704643577
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c33e0cc80f2330ccc10cf00c1c3c0030c0c3330cfc0fc1
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 1717443577
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1cfc033c03040f000c3030ccc30f0
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303c33e3f0433203c8cc3
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 1720643577
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c33e0cc80f2330ccc10cf00c1c3c0030c0c3330cfc0fc1
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 1727043577
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1cfc033c030733000c30300cc30f0
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303c0c30cc80f20cf8cc3
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 2949443577
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb30103070c10cf0f3c00c003c30f3001
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330fcc3303fc033cc80f2033bf03
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 2955843577
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c833203070c100c8f3cc004c3c00c003c0cf3301
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ffc0ccc3f30cc03f00c30e03c800e0338f03
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 2959043577
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c80c10c07301c304f3c0004c3c00c003c0cf3001
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f3c3c00f330fcc3303fc033c0c0ce3cc80f2300ff03
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 2965443577
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb30103070c10cf0f3c00c033030f3001
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330fcc3303fc033cc80f2033bf03
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 2968643577
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c32cc040c1c304f3cc004c3c00c003c0cf0301
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ff03330fcc3300fc033cc80f20338f03
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 2971843577
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cc040c1c304f3c00c0c3c0cf3001
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330fcc3303fc033cc80f2033bf03
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 2975043577
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80c1c304c323cf300100c0c3c0cf3301
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330fcc3303c30303c80cef00ff03
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 2981443577
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cc040c1c304f3c00c0c3c0cf3001
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330fcc3303fc033cc80f203fbf03
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 2987843577
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c8f32fccbc32c304c320ccb301fcf30010cf003030f3c3c3cf00c1
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff03cf0ff30ff03330cc0ff3f80fe33f8f3e30fbc3efcfbc03
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 2991043577
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cc040c1c304f3c00c0c3c0cf3001
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330fcc3303fc033cc80f203fbf03
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 2997443577
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04c3203070c10f04f3cc004c3c00c03f00cf3301
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3fcc33f0ffc3f00ff033cc80f203f8cc3
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 3000643577
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c130c80c1c3043c13cf300100c0c3c0cf3301
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3fcc33f0ffc3f00ff033cc80f203f8cc3
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 3007043577
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c833203070c1cf04f3cc004c3c00c03300cf3301
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3c3c33f0ffc3fc0ccc303c80fef00fcc3
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 4226243577
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cbc03200cc8c0f200cf000c1000c0c03cf00f0c032
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fcc03cf00ffc03f30033c3cbf0f2033c830c3
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 5506251577
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0fcc0c0f2c00f0c3033433c0304f3000c0c3000f0332
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 5506259577
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d0334301030400d00f033c00c0c303cc0001
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f0c3330cc0f300f3030cc80f2c00cf03
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 5506275577
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cd0cc80f23cc033c00c0c300cc00c1
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f003cc0f0c3f0c30c0f303030ccc3
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 5506291577
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0fcc0c0f2c00f0c3033433c030433000c0c303cc0332
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 5506299577
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c040c1033403c00c0c303cc033c
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303f30303cb003300cf03
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 5506307577
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc30f003cc0ccc30cc80c10334f3000c0c300cf00f2
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 5506315577
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0fcc0f0030c0f0c30cc80c10334f3000c0c300cf00f2
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 5506355577
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc30f003cc0ccc30cc80c103f4f3000c0c300cf00f2
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 5506371577
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203043c103f43f000c0c303cc033c
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303ccc3c00f303c30f3c3
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 5506379577
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83c103f433c00c0c303cc00c1
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303ccc3c00f303c30f3c3
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 5506395577
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203040fd0cc8f3000c0c300cc033c
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303c3c3cc0f0c3330f3c3
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 14466259577
noncomputable def c1519tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3040001c0004c33c00cf3033cf0cf0c03c000f3003c3c3c000303c0c3f030fc3c3c03c
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c80032c00c8f3cd0cf3733cdfcf34f0cd0c33730cd30337000d30037c00df0337f0cd
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1519tll c1519tlr
noncomputable def c1519trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33cb0cf2333cbf0f2cc3c8f0f2033cbc0f2c03c8c0f2f0cc80332c0cc8c332003c830f2
noncomputable def c1519trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33fcccfcf33ffc0ff303f3c0fc333fcc30f30030c30ffcf2cf3c8fcf20c00c303f
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1519t⟩
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tll.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlr.values = true := by
  decide +kernel
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trl.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trr.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 14466291577
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3f0cc3f03c8fcd0cc8cc30307ff00cf3f3000c3c30f3c0ccd
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 14466299577
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433c00040c1f3c3ff000c3c30fcc003c
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f03c8c033f340320cc8f03
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 14466315577
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff00cf00c133c3cf000c3c30fcc0ff0
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f0cc3f0cfc3033f3433203c8cc3
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 14466379577
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0433c0307cf000c3c30fcc3ff0
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fc0f20ff4ffd0cc8cc3
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 15749443577
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cc10cf3c01fc070f00fc333000c303003c33f0
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3c38cc33f0c0f2303bfc10f04fc10cc830e
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 15755843577
noncomputable def c1525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf007f010cf333c00c003cc0f0f3c
noncomputable def c1525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbf3203cb0f20ccb332f304032c0c8f32
noncomputable def c1525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1525tll c1525tlr
noncomputable def c1525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338f0efc380cef03830e003b00e303b30e
noncomputable def c1525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cfccc3f338c033c0fcc3
noncomputable def c1525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1525trl c1525trr
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1525t⟩
theorem c1525tll_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tll.values = true := by
  decide +kernel
theorem c1525tlr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tlr.values = true := by
  decide +kernel
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1525tll c1525tlr (by decide +kernel) c1525tll_closed c1525tlr_closed
theorem c1525trl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525trl.values = true := by
  decide +kernel
theorem c1525trr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525trr.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1525trl c1525trr (by decide +kernel) c1525trl_closed c1525trr_closed
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 15765443577
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3c380f23038cc3f307f01030433c00c003cf004332
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 15771843577
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320307cc100cbc0100c003c0cf3f01
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfccc330fcc030038c0e3c38f03
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 15775043577
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332fc040c1f307c0100c033c3004f01
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fc0030038c0e3c38cc3
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 15784643577
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcf3e03c8c3e330c0c1f307c0100c033cfc04332
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 15787843577
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc80f2f0c80c1f304332f004f3cfcf3c3c00c0c3c0cf3f01
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f30fccc3f30fc3ff00ccfef3fbf3ef0f8f3e03fbf03
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 15791043577
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332fc040c1f304f3c00c0c3c0cf3c01
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330fcc330ffc0330f8f3e03fbf03
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 17039043577
noncomputable def c1532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf033c00c0c3cf0f333c
noncomputable def c1532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbf3203cb33230cbc320cc8f32
noncomputable def c1532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1532tll c1532tlr
noncomputable def c1532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330fc03fc0cccef3c80cec33bcce
noncomputable def c1532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f00ff03f30fc33f
noncomputable def c1532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1532trl c1532trr
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1532t⟩
theorem c1532tll_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tll.values = true := by
  decide +kernel
theorem c1532tlr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tlr.values = true := by
  decide +kernel
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1532tll c1532tlr (by decide +kernel) c1532tll_closed c1532tlr_closed
theorem c1532trl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532trl.values = true := by
  decide +kernel
theorem c1532trr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532trr.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1532trl c1532trr (by decide +kernel) c1532trl_closed c1532trr_closed
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 17045443577
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc80f20307c320cc833c3cf0c3c00c0330f0f3f3c
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcc330ffc3ff00ff030338ccef338cc3
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 17055043577
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cbf32f0c833203c8f3cfcf3c3c00c0c3c0cf00c1
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfff03330fc03333bcce0c0fcc3
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 17061443577
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c80c1f0c83320cf0f3c00c0c3cf0f3f3c
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcc330ffc3ff00ff0303f8cfef3f8cc3
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 17077443577
noncomputable def c1536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f3c33f3cfcf0f033c00c03f030f0f3c
noncomputable def c1536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc80f2f3c83f2f0c8332fff00c10f07f32
noncomputable def c1536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1536tll c1536tlr
noncomputable def c1536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330fffef00ff03f3f83fefcf80fe33f8ffe
noncomputable def c1536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3f0ffc330fff3f
noncomputable def c1536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1536trl c1536trr
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1536t⟩
theorem c1536tll_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tll.values = true := by
  decide +kernel
theorem c1536tlr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tlr.values = true := by
  decide +kernel
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1536tll c1536tlr (by decide +kernel) c1536tll_closed c1536tlr_closed
theorem c1536trl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536trl.values = true := by
  decide +kernel
theorem c1536trr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536trr.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1536trl c1536trr (by decide +kernel) c1536trl_closed c1536trr_closed
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 17087043577
noncomputable def c1537tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323cf3f3c0307c3c00c033030f033c
noncomputable def c1537tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbf3e03fbff2fcc80f2f3cbc3e
noncomputable def c1537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1537tll c1537tlr
noncomputable def c1537trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f30c3c33f0ff033ffbffef00ccc3
noncomputable def c1537trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0fcf3ffcffcff
noncomputable def c1537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1537trl c1537trr
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1537t⟩
theorem c1537tll_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tll.values = true := by
  decide +kernel
theorem c1537tlr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tlr.values = true := by
  decide +kernel
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1537tll c1537tlr (by decide +kernel) c1537tll_closed c1537tlr_closed
theorem c1537trl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537trl.values = true := by
  decide +kernel
theorem c1537trr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537trr.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1537trl c1537trr (by decide +kernel) c1537trl_closed c1537trr_closed
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 18325443577
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ffc0c0cef00ccc30cc8f3c0304c3c00c03300cf00f2
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 18328643577
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320c040c100c833c00c003c30f0f3c
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330fcc330fcf030338c03f00ff03
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 18335043577
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ffc0fc030c0ccc303c80c10cc833c00c0c3c3cf00ce
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 18357443577
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203043c10cc833c00c03f030f0f3c
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffc330ffcc3f00ff03330cfc3
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 18360643577
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83c10cc8f3c00c0c3c0cf00c1
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffc330ffcc3f00ff03330cfc3
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 18367043577
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe030433203c833c00c033030f0f3c
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffc330fc3c3fc0ccc3f30cfc3
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 1736667217
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38cc3330430d00c30300304332
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 1739867217
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38cc3330430d00c30300304332
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 1743067217
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0030c30c300c380332003c8330300c3430c1030340301000c0c030003040c32
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 1749467217
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c10f304cff0333c0c3f000304c33033cc00c30000c0c030330c0c0f0
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c300f0c30c3cc30f03c0cf200c3803320ff04030d003c80f0e
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
