import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part177
noncomputable def c1435M : Machine 4 := unpackMachine4 9707917217
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5231c252ace000f0940004631c2500014b38a04004e2918e00000000ca040006f14615001318c6380bd98078dd02f678de37400048f148b00000000060167480001800013bc522c0004d2318e0
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2e378a77017a3c5276c05eef149db00018a59c5c0004638483000148e120c0558078a1f2ace000120c002800058e000b8a5bae805eef1bc4d000a3c52cb405e8f1bc4d01560000e08000628c483
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103357477) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xde363c6f1bc0078c52dbc5078a6291a46318c40018000), (unpackWindows 5 3 5 0xbd0156559c0028000), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103357477) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 16107917217
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ccc3ef0f833ff337cf133340f100c3c3033c7c32
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 17387917217
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fcc3ef0cc33f33cbccdf0c80f100c3c303337cf2
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 22507917217
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f337fccd03334f0cdfc3343ccd003c433f00ffc030f0000c3f0300f3c00cf1
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f00cfc0f33fc0fc333ffc0cc303e0ccf8f0f203f34f0323f3c80333
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 23787917217
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f8333e3c3cbf0f20c0fbf0cd3c0c800f1000c3f0303c337f032
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33ffc0cff03f0ccfc3cfe3f3fbf0fefccf8f0fe033fbfcfe
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 2) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 747933537
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffe30fbc3e33f7cfdf0c8cfe
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 747973237
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3230f8cfd03c70f1f3f4fcc0f333cc0330030f0c000cc333fcc
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 747973257
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f43f1ff300f103f7ff00f303f000c3c303fc0fcc
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3333fbcfe3ffbc3230f8ffd0ff73fdfff7c3e
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 747973277
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3303fb0fef0c8cfdf3f4c3e03c4fccff303cc00c3c30cf330f1
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 747973337
noncomputable def c1444tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c3c033fff0ff3c3f3f000033f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1444tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fccc0cf33ff0c0fc30ff0cfc330f30cfcc30fc0c030303c0cff0300f0c
noncomputable def c1444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c1444tll c1444tlr
noncomputable def c1444trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffdffff4f3fd3f3f7fcfdfcff400f13c3f4ffccfcf303fccfff33f0fd
noncomputable def c1444trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f3fffcff0f3fcccfff33ff3cc3c3efc0ccff323f0c8f3320c0fbfc33
noncomputable def c1444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1444trl c1444trr
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1444t⟩
theorem c1444tll_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tll.values = true := by
  decide +kernel
theorem c1444tlr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tlr.values = true := by
  decide +kernel
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c1444tll c1444tlr (by decide +kernel) c1444tll_closed c1444tlr_closed
theorem c1444trl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trl.values = true := by
  decide +kernel
theorem c1444trr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444trr.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1444trl c1444trr (by decide +kernel) c1444trl_closed c1444trr_closed
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 747973437
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f3f40f133f7c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 747973457
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0cccfdf3f7c323ff3ffc00c3c300ff00f1
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 747973477
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0fbc3230f8cfe33f7ffc03c43fc00c3c303ff3cfd
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 747973537
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfff00f10fc43fc00c3c300fc0ffc
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfef0c8c3ef0fbcfe
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 747973557
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f10fc4cfd0ff0ffc00c3c300fc3ffc
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffe30fbc3e3ff7ffdf0c8cfe
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 747973577
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0320c0f8f0fdfc3f4f0323cff3f3fc000c3f0300cff000f1
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 747981217
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff43f100c3c3003c4cfd
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfef0c8c3ef0fbcfe
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 747989217
noncomputable def c1452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffe30fbcfdf0c80f100c3c3033f7c3e
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1452t⟩
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  decide +kernel
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 4587997217
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff0cc0fec3f83cff0c8cfdf3f40f100c3c30c3c4c3e
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 9707997217
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1560000e08002800058e000ae73a394002c9ce8e5000b793a3940004aac2812ace000ee9400000032810000000060167480001800000e8b0a040028ef2aad
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5cde4e74701723bc9d5c055807791f0172e739d1c05cc9ce7470000e74585c00049d1617000b27472c8002de55cb22ace000120c0005e55617
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731716786) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3bde551de52745ce8de4e939ce7380018000), (unpackWindows 4 3 5 0x156559c0028000), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731716786) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 10987997217
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f8f03e3cfcbf0f20cfcbf3f2fc0cbf0fd3c0c800f1000c3f0303c3f4f0f2
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffc33ff00f3c33c33cfffcf83f3e3fcfbf33e0ccf8f33e03cfbf033
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 16107997217
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ef0cc3ff33f7cfd00c3c3003c7c32
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 17387997217
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0cccfef3f83ff30fbcfdf0c80f100c3c3033f7c3e
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 18667997217
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30fbcfdf0c80f100c3c3033f7c33
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 22507997217
noncomputable def c1459tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f978ef19ad000b19d6795eb38003ba5000a3bc66b4b978ef19ad000119b4a04000566d2810000000060167480001800000000ca04ab38003ba5
noncomputable def c1459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb3acf2d8002800058e7e5e0001638002de33cb67e5f59d679405580003827e5f19d6794002d6759e52e5f59d67972f58000382
noncomputable def c1459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796656097765) c1459tll c1459tlr
noncomputable def c1459trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb97ceb3cd67e5f3acf35b2fcd6757ce2e5f78cf359f97de33cd6017319d5f3b2fcc6757ce7e5e01df31805c8ef17cecbf23bc5f3805cd6757ce
noncomputable def c1459trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcbf33aceafc05cde33abfcbf378ceafc05cceb3abf00013acda5c055807789f2ace000120deb38000483000178cda5f2f5807789f
noncomputable def c1459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503753803742) c1459trl c1459trr
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796582706374) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xef59d633aceb3bc663bc40018000), (unpackWindows 10 3 5 0x32fc80b97e5e5cbf2f580ab7ace559c0028000), c1459t⟩
theorem c1459tll_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tll.values = true := by
  decide +kernel
theorem c1459tlr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tlr.values = true := by
  decide +kernel
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796656097765) c1459tll c1459tlr (by decide +kernel) c1459tll_closed c1459tlr_closed
theorem c1459trl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trl.values = true := by
  decide +kernel
theorem c1459trr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trr.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503753803742) c1459trl c1459trr (by decide +kernel) c1459trl_closed c1459trr_closed
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796582706374) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 23787997217
noncomputable def c1460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230f8cfd00c3c3003c7cfd
noncomputable def c1460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffffef3f83fe3ffbc33
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1460t⟩
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  decide +kernel
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 1067877257
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333fbcfe00ccc3effc700df0cbc3e
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 1067893257
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc30cd3c0c8303e3c33000f1000c0f03000c33c00d
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 1067917257
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330cfc3ef0c8c3e33f800d03c43f1333003003c00ccf33300d
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 1067973257
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc703dff303cc3f300f13330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cfcfef0f8cfe3ffbffdf0cb3fdc3f43fd3ff4c3e
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 1067997257
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff703d03c43f103f43cc3f30ccc00c03f0f333fcc
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf3f0cccf30fcfcfe3ffbc3ef0c8c3e33fbffe
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 6187845297
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff3f8033f0cfc3effc7c3230f8cfe
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 12587845297
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fc33003c033f0f8cfe30cfc3203c43f1333003003c00ccf330c3e
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 25387845297
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e33fbc3203c43f130f83cc3f30ccc00c03f0f333fcc
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffffcf03fc3ffcf30fcfc333ffbffe33ccff3
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 1067845337
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0323f0c8f3cc3ff3000f10fc30f0cc000c00c0c0cc30fccc
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333fcc8303e0f0fbf333
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 1067853357
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c43f13fc4ccc00c00f0c3c3ccc
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e3c37f0df0cbc3e
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 1067861357
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc333c37f0df0cb0f10c37ccc00c0ccc03c730d
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 1067893357
noncomputable def c1472tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf303ccc3f33030cc000c00c3003030f0cc
noncomputable def c1472tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c830323c0c8330d000c400f100c343f0d
noncomputable def c1472tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c1472tll c1472tlr
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcffcf3fcfcfff33fccccff33fc3cffc33fc0ccfc330f0f8f3323fcc8303e3c0ccf333
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1472t⟩
theorem c1472tll_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tll.values = true := by
  decide +kernel
theorem c1472tlr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tlr.values = true := by
  decide +kernel
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c1472tll c1472tlr (by decide +kernel) c1472tll_closed c1472tlr_closed
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 1067901357
noncomputable def c1473tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4f3cc0ff30ffcc0f330fccc000c030cc3c33033cc
noncomputable def c1473tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c830323c0c83c320cc340f0d003c40c0d00c343f0d
noncomputable def c1473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c1473tll c1473tlr
noncomputable def c1473trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccff0333f0cffc330c0f83c3e3ccc83f323fcc8f033
noncomputable def c1473trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffccf3f3fcfccfff3fc3ccfcf33fccfff333c3cffcf3
noncomputable def c1473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c1473trl c1473trr
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1473t⟩
theorem c1473tll_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tll.values = true := by
  decide +kernel
theorem c1473tlr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tlr.values = true := by
  decide +kernel
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c1473tll c1473tlr (by decide +kernel) c1473tll_closed c1473tlr_closed
theorem c1473trl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473trl.values = true := by
  decide +kernel
theorem c1473trr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473trr.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c1473trl c1473trr (by decide +kernel) c1473trl_closed c1473trr_closed
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 1067933357
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e3ff7f3d0ff7ffd0cf7ccc03c7cf000c0cf03330f3d
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 1067941357
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfc323cf7f3d30f8cf1f3c7ccc00c0ccc03c433d
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 3627845377
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0f130cb03100c0cccf3300f1
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ff3ef0cf33ef3c8c3e0cf8f3e
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 12587845377
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbc3233cbcf2f3300f100c00f033303f1
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cc00f303ccfe0cf8f3efcf8033
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 16427845377
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3cf8c3e0cfbf3e33c80f1f0cbccc00c0cccf0c7cf2
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 25387845377
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f833effcbcf23fc8c3ef0c80f10fc4ccc00c03f0f330cf2
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffffef0cfcfefcf8cfe3ff83f3
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 2347845397
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c43f13fc4ccc00c00f0c3c3ccc
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fcfe30fbc3e33fbc33
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 3627845397
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0cc30fcc3f0f1f0cbccc00c0ccc03c4c3e
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 4907845397
noncomputable def c1482tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f65da2c002099764d2cdd000991ccb7400264734dd000991c0001d975c50055800991c0000000060000075c91800001d9746020dd000991c
noncomputable def c1482tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabcf65d9348375d9764d0008765d934016dd9764d0abb765d934b37499764d32dd265d9342aec99764d0abca65d934837499764d34dd265d934
noncomputable def c1482tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24467855668) c1482tlll c1482tllr
noncomputable def c1482tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058e000bd72563acdd0000382cb740000e0b4dd00003820000e48ca040004ba3281cb75d9764d34dd765d9340000000ca040558000382
noncomputable def c1482tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd3740025b2a0dd00096cab3740025b2b2dd00096ca2af3d975ae805b00096ca000bd975638055cbaeca62af29975ae8abc80096ca
noncomputable def c1482tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711316878) c1482tlrl c1482tlrr
noncomputable def c1482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3083105327412) c1482tll c1482tlr
noncomputable def c1482trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32dd765d6cad375d975b28abcf65d6ca8375d975b2acdd765d6cacb749975b2b4dd265d6ca2af29975b2a0dd265d6cab3749975b28abb765d6ca
noncomputable def c1482trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e9a000349c0004bb48172d9a000349d7968000d272ace000120dba380004830021d975b480558132cf601572ecb3d80004bae483
noncomputable def c1482trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2187712210) c1482trll c1482trlr
noncomputable def c1482trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x106cbb2eeb2d9b2ecbbad7668132eeb5e5a04cbbadba68132eeb01572ecad9c1068132eeb00012ecbb0c002cbb2edb01572ecbb6cb668132eeb
noncomputable def c1482trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e9b2ecb5dc106cbb2d775d9b2ecb5dd796cbb2d775d9a04cb5dd7968132d775e5b2ecbbadba6cbb2eeb041a04cb5ddba68132d77
noncomputable def c1482trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1608141975275) c1482trrl c1482trrr
noncomputable def c1482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672344879) c1482trl c1482trr
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737432426186) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xecba99765d90132975dd7240048000), (unpackWindows 16 3 5 0xd37596eacdd41ba2af255d805b00106e9abcb576696cd041a02ac0028000), c1482t⟩
theorem c1482tlll_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tlll.values = true := by
  decide +kernel
theorem c1482tllr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tllr.values = true := by
  decide +kernel
theorem c1482tll_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24467855668) c1482tlll c1482tllr (by decide +kernel) c1482tlll_closed c1482tllr_closed
theorem c1482tlrl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tlrl.values = true := by
  decide +kernel
theorem c1482tlrr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tlrr.values = true := by
  decide +kernel
theorem c1482tlr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711316878) c1482tlrl c1482tlrr (by decide +kernel) c1482tlrl_closed c1482tlrr_closed
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3083105327412) c1482tll c1482tlr (by decide +kernel) c1482tll_closed c1482tlr_closed
theorem c1482trll_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trll.values = true := by
  decide +kernel
theorem c1482trlr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trlr.values = true := by
  decide +kernel
theorem c1482trl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2187712210) c1482trll c1482trlr (by decide +kernel) c1482trll_closed c1482trlr_closed
theorem c1482trrl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trrl.values = true := by
  decide +kernel
theorem c1482trrr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trrr.values = true := by
  decide +kernel
theorem c1482trr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1608141975275) c1482trrl c1482trrr (by decide +kernel) c1482trrl_closed c1482trrr_closed
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672344879) c1482trl c1482trr (by decide +kernel) c1482trl_closed c1482trr_closed
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737432426186) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 8747845397
noncomputable def c1483tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3330c0c00c00f00033c0c
noncomputable def c1483tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3cbff230fbc32ff300f10fc7f32
noncomputable def c1483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1483tll c1483tlr
noncomputable def c1483trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300cfc33fcccffefcf8cfef3fbffe
noncomputable def c1483trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f003cc0ff03cf0f
noncomputable def c1483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1483trl c1483trr
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1483t⟩
theorem c1483tll_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tll.values = true := by
  decide +kernel
theorem c1483tlr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tlr.values = true := by
  decide +kernel
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1483tll c1483tlr (by decide +kernel) c1483tll_closed c1483tlr_closed
theorem c1483trl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483trl.values = true := by
  decide +kernel
theorem c1483trr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483trr.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1483trl c1483trr (by decide +kernel) c1483trl_closed c1483trr_closed
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 11307845397
noncomputable def c1484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13f33fcc03c4ccc00c00f00333ccc
noncomputable def c1484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3effc803e30fbf3230cbc323ccbcf2
noncomputable def c1484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1484tll c1484tlr
noncomputable def c1484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cfc330cccffefcf8cfef3fbffe
noncomputable def c1484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30ff3cfff3f03cf0f
noncomputable def c1484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1484trl c1484trr
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1484t⟩
theorem c1484tll_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tll.values = true := by
  decide +kernel
theorem c1484tlr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tlr.values = true := by
  decide +kernel
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1484tll c1484tlr (by decide +kernel) c1484tll_closed c1484tlr_closed
theorem c1484trl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484trl.values = true := by
  decide +kernel
theorem c1484trr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484trr.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1484trl c1484trr (by decide +kernel) c1484trl_closed c1484trr_closed
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 12587845397
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbc3e3cfbff2fccbcf230f83f1ff300f1f33003003c0ccc3f33c32
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30f303fc0f3c3fff3fccfcf300cfcfe3ffbffef0cc00f
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 16427845397
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3330fbc3e0cfccf1f3c7ccc00c0ccc03c7c32
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 17707845397
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f30fbc330cffc3233cbccc00c0ccc03c7cf2
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 18987845397
noncomputable def c1488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4fccff33ccc00c00f033303cc
noncomputable def c1488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbc3e3cfbff2f0cbf32f3c8c3e
noncomputable def c1488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1488tll c1488tlr
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33fffcfc3f3cffcf3fccccf3f0cfcfe3ffbffe0cccff3
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1488t⟩
theorem c1488tll_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tll.values = true := by
  decide +kernel
theorem c1488tlr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tlr.values = true := by
  decide +kernel
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1488tll c1488tlr (by decide +kernel) c1488tll_closed c1488tlr_closed
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 21547845397
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0fbcf2f0cbf32ffc80f13f33fcc333003003c00ccf3303f1
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cffff3f0fcf3ffccfc330cccffe33fbcfefffbcf3
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 24107845397
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ef0f8f3effc80f2f3c8c3ef0cbfcc03c7ccc00c0ccc3f33f32
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3ff3cfc33fcccffe33fbcfefffbff3
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 25387845397
noncomputable def c1491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32ff300f10fc7ccc00c03f03330fcc
noncomputable def c1491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33fbc3ef3cbff230f8f3e
noncomputable def c1491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1491tll c1491tlr
noncomputable def c1491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f3ffcc0f3fffbc33fccfcf3
noncomputable def c1491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c1491trl c1491trr
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491tll_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tll.values = true := by
  decide +kernel
theorem c1491tlr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tlr.values = true := by
  decide +kernel
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1491tll c1491tlr (by decide +kernel) c1491tll_closed c1491tlr_closed
theorem c1491trl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491trl.values = true := by
  decide +kernel
theorem c1491trr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491trr.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c1491trl c1491trr (by decide +kernel) c1491trl_closed c1491trr_closed
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 1067901437
noncomputable def c1492tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c1492tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf3f33c3fcf3fc3c3c0f3f03c3f0f0f33c
noncomputable def c1492tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1492tlll c1492tllr
noncomputable def c1492tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0f3fcfcff0fcfc3c3f3f0fc0f3f3fcfc
noncomputable def c1492tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf037f00d03034300d000c400f100034f00d
noncomputable def c1492tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1492tlrl c1492tlrr
noncomputable def c1492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1492tll c1492tlr
noncomputable def c1492trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c334ff0dffc37f30dff034330d3cc343f0d
noncomputable def c1492trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cbffcd0c0cbf3cd3f337fccd3cf34ffcd
noncomputable def c1492trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1492trll c1492trlr
noncomputable def c1492trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0ccf033fc0cc303e3f0c8f3323fcc83c3e
noncomputable def c1492trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcffcf3fcfcfff333cccff3333fccff0f3
noncomputable def c1492trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c1492trrl c1492trrr
noncomputable def c1492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1492trl c1492trr
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1492t⟩
theorem c1492tlll_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tlll.values = true := by
  decide +kernel
theorem c1492tllr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tllr.values = true := by
  decide +kernel
theorem c1492tll_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1492tlll c1492tllr (by decide +kernel) c1492tlll_closed c1492tllr_closed
theorem c1492tlrl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tlrl.values = true := by
  decide +kernel
theorem c1492tlrr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tlrr.values = true := by
  decide +kernel
theorem c1492tlr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1492tlrl c1492tlrr (by decide +kernel) c1492tlrl_closed c1492tlrr_closed
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1492tll c1492tlr (by decide +kernel) c1492tll_closed c1492tlr_closed
theorem c1492trll_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trll.values = true := by
  decide +kernel
theorem c1492trlr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trlr.values = true := by
  decide +kernel
theorem c1492trl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1492trll c1492trlr (by decide +kernel) c1492trll_closed c1492trlr_closed
theorem c1492trrl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trrl.values = true := by
  decide +kernel
theorem c1492trrr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trrr.values = true := by
  decide +kernel
theorem c1492trr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c1492trrl c1492trrr (by decide +kernel) c1492trrl_closed c1492trrr_closed
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1492trl c1492trr (by decide +kernel) c1492trl_closed c1492trr_closed
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 1067973437
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f3f40f133f7c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 1067981437
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f133f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3efff7c3230f8cfe
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 1067989437
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4cfc00c3c30f0f3cfc
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfe30fbc3e33f83fe
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 1067981457
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c0cfcf3f03f1
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3efff7c3230f8cfe
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 12587845497
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cfc3e33fbc33f0c80f10fc4cfc00c00f0f3f0c3e
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 25387845497
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbc3230fbc3ef3f00f100c03f033f03f1
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f3ffbffef0cccff
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 1067845537
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfc00c03f033f03fc
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfef0c8c3ef0fbcfe
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 1067853557
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff103c43f13fc4cfc00c00fcc3f3cfc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e3f37fcdf0cbc3e
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 1067861557
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f1003403100c0cfcf3f00f1
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3230fbfcd0f373cd3f34c32
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 1067869557
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fbc3330fbfcdf0c80fecf370f10f37cfc00c0cfc03c4fcd
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 1067933557
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfffdf0c8c3e03c43fd00c0cfcf3f0ffd
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 1067941557
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 1067949557
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3ef0c8c3e33f83fd3ff7cfc00c0cfc03c7ffd
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 1067973557
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3efff7c3230f8cfe
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 1067981557
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefff8cfe30fbc3ef3fbffd0ff4ffd03c403033f3cfc0fc7c32
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 1067989557
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fbf3fd3c0cbf032003c433fd000c0f0fcfc3f0f3fd
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 1067845577
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fe33fbcfe3ffbc3230fbcfc00c0cfc03c7c3e
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 2347845597
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1f0cbffccff0ffc03c4cfcf3f00fc00c03f0c3f03fc
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3fcfff30f3fffef0cfcfef0f8cfe3ff83f3
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 4907845597
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3f0fef0cf3cf30fb0f1f0cbcfc00c0cfc03c40fe
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 6187845597
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c320fc73f13fc7cfc03c70f000c00f033f30f1
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fc33003fcfef0f8cfe00cc0cf
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 8747845597
noncomputable def c1513tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc0cf0f3cfcf0c3c00c03300fc3c3c
noncomputable def c1513tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffc83f13ff3ffc03c7c32
noncomputable def c1513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1513tll c1513tlr
noncomputable def c1513trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3fffbc33fccfcfe3cfbf3e33f8ffe
noncomputable def c1513trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cfffcfc0ffc3cccf
noncomputable def c1513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1513trl c1513trr
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1513t⟩
theorem c1513tll_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tll.values = true := by
  decide +kernel
theorem c1513tlr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tlr.values = true := by
  decide +kernel
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1513tll c1513tlr (by decide +kernel) c1513tll_closed c1513tlr_closed
theorem c1513trl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513trl.values = true := by
  decide +kernel
theorem c1513trr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513trr.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1513trl c1513trr (by decide +kernel) c1513trl_closed c1513trr_closed
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 11307845597
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3effc8c3ef3c833233c8ff20fc43fc03c4cfc00c03f0f3f3c32
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03c3f33fcfccff0ccffefff8cfe3cfbf3ef3f8cf3
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 12587845597
noncomputable def c1515tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fff00f10fc7cfc00c00f033f0ffc
noncomputable def c1515tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33fbc3ef3cbff230f8f3e
noncomputable def c1515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1515tll c1515tlr
noncomputable def c1515trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3ffcc333fff8033f0cff33
noncomputable def c1515trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3ff0ff03c30f3c3fccf
noncomputable def c1515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c1515trl c1515trr
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1515t⟩
theorem c1515tll_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tll.values = true := by
  decide +kernel
theorem c1515tlr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tlr.values = true := by
  decide +kernel
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1515tll c1515tlr (by decide +kernel) c1515tll_closed c1515tlr_closed
theorem c1515trl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515trl.values = true := by
  decide +kernel
theorem c1515trr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515trr.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c1515trl c1515trr (by decide +kernel) c1515trl_closed c1515trr_closed
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 15147845597
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc330ffcfff03c7c3200c0cfcf3f0c3e
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 17707845597
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3333fbcfe0fffc3230fbcfc00c0cfc03c7c3e
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 18987845597
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc3230fbcfc00c0cfc03c7c33
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 21547845597
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff3ffbffef0f8cfef3fbc33
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 24107845597
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc8c3ef0f80f100c0cfcf3f3c32
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc330ff8ffefff8cff
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 25387845597
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fc7c3230fbcfc00c03f033f00f1
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc33f3f8ffefff83f3
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 1131853537
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc43fc03f30fccff0ff0ffc3cf000c0cf00fc303c
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3333fbcfe3ffbc3230f8fcdf3343cdff37c3e
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 1131853597
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff37ccd0fc4ccd0f343fccff00fc00c303cc3f00f1
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccffefff8cfe30fbc3ef3fbc33
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 21611877217
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff37ccd0fc4ccd0f34ff0ffc3cf000c0cf00fc00f1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fcffefff8cfe30fbc3ef3fbc33
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 1131893237
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fc300f10fc430c00c00f0c3c0f0c
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e3337ccdf0cbc3e
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 1131893257
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc333337ccdf0cbf0c03c730c00c030c3c330f1
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 1131893297
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4ff1ffc7f0c00c030c3c300f1
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cccfef0c8c3ef0fbcfe
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 1131893337
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0323f0c8fccd3cf34ffcd0fc3000f1000c00c0c0cc30f0cd
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333fcc8303e0f0fbf333
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 1131893357
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0323f0c8fccd3cf34ffcd003c40c0d000c0330c0fc30f0cd
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333fcc8303e0f0fbf333
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 1131893457
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfc323337ccd30f80f133c4f3c00c033cfcf3cf1
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 1131901217
noncomputable def c1531tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc334330d03c343f0d003c40c0d000c00031030c4030d
noncomputable def c1531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c830323c0c83c323cf343fcd0f334fccd0cf34ffcd
noncomputable def c1531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1531tll c1531tlr
noncomputable def c1531trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccff0333f0cffc330c0f83c3e3ccc83f323fcc8f033
noncomputable def c1531trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffccf3f3fcfccfff3fc3ccfcf33fccfff333c3cffcf3
noncomputable def c1531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258867) c1531trl c1531trr
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1531t⟩
theorem c1531tll_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tll.values = true := by
  decide +kernel
theorem c1531tlr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tlr.values = true := by
  decide +kernel
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1531tll c1531tlr (by decide +kernel) c1531tll_closed c1531tlr_closed
theorem c1531trl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531trl.values = true := by
  decide +kernel
theorem c1531trr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531trr.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258867) c1531trl c1531trr (by decide +kernel) c1531trl_closed c1531trr_closed
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 2411909217
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf334cf100c303003c7cf1
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ff3ef0cc33ef3c8c3ef0f8f3e
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 15211909217
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3cf8c3e0cfbf3e33cbccdf0c80f100c3c303337cf2
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 2411917217
noncomputable def c1534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3fc7ff133340f100c00f0c3c03f1
noncomputable def c1534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fcfe30fbc3e33fbc33
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  decide +kernel
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 1131933537
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3ef3f7c3230f8cfe
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 1131973237
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e33f40f1c3c7cfd3f303cccf300cc00c000cc333fcc
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 1131973257
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c43f103f43cc3f30ff000c03f0ffc3fcc
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3333fbcfe3ffbc3230f8ffd0ff73fdfff7c3e
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 1131973277
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fbc3330fbcfdf0c80fec3c7fcc03c73cc00c03cc3f30cfd
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 1131973337
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffd003c4f0fd3f3f433cc000c00c3003c303fcc
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3ff0cfff33fcfcc3c3e3f0c8ff320c0fbf033
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 1131973437
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f3f40f133f7c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 1131973457
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfdf0c8c3efff00f100c03fc3ff0cfd
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 1131973477
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cfc3ef0c8c3e33f80f133f4ffc00c03fcfff3cfd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 1131973537
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4ffc00c03f00ff3ffc
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfef0c8c3ef0fbcfe
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 1131973557
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f133f7cfd3ff3ffc00c03f00ff00f1
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3efff7c3230f8cfe
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 1131973577
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fbf0fd3c0cbf032fcff000f1000c033fc3cff0f0fd
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 1131981217
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefff8cfe30fbc3ef3fbffd0ff4ffd33f403003c43f1f3f7c32
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 1131989217
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fe33fbcfe3ffbc3230f8cfd00c00f1f3f7c3e
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 8939845237
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fc300f10fc430c00c00f0c3c0f0c
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333ccfef0c8c3ef0fbcfe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 8939845257
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0c8c3ef0cff0c03c730c00c030c3c330f1
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 8939845297
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccf3ec0cfff2fccbcf230f80f13c33f0cf0300300cc0c0c0c33c32
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03ff0ff33cff30fcf3f333cff3303cf0f3f3cfff3
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 8939845337
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff203c7c32fcc830c3c30c0c00c000cf033f0c
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33cfbc33fccfc0f
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part177
