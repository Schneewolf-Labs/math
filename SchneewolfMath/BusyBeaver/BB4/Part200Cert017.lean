import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1438M : Machine 4 := unpackMachine4 9667103497
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0fcc0f20fcbc0f30340f10034ffc00c0cfc00c4f0d
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 9667119497
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf003c3f20fcfc0f3c340f13034ffc00c0cfc00c40f2
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 9667151497
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf23cf7c32fcc80f130f4ffc00c0cfc0cc433d
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf0fcfc0f0fc8ff2ffcbf0f
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 9667175497
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c43f100f4cfc00c00f003f0ffc
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fc83f3303cf0f
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 9667183497
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03c3f20fcff0f3cf43f130f4ffc00c0cfc03c40fd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 9667199497
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf033fccff03c3f20fcff0f3cf40f130f4ffc00c0cfc0cc40f2
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 10950247497
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf10fc4ffc33f03fc03c43f0cfc00f000c3030c3c00fc
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf303fc0ff33cf0e0f38c0e0fc800e0c383f3
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 10953447497
noncomputable def c1445tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c403f1f00c400f1303c7f3fc0fff3f0fc000c03f3c0cff3fffc
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc80ff200fc833f23cfc80f323c3c8cff1f0fc40ff1f3fc7f0f2
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1445tll c1445tlr
noncomputable def c1445trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc380cf303c383f0e3fc38330e3cc38f00e3ffcbfff2fc03bf30e
noncomputable def c1445trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcffcf3c0fcf0ff3ff0cf0cf3ff00f03fccfff33c33cf3cf
noncomputable def c1445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c1445trl c1445trr
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1445t⟩
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tll.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tlr.values = true := by
  decide +kernel
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445trl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trl.values = true := by
  decide +kernel
theorem c1445trr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trr.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c1445trl c1445trr (by decide +kernel) c1445trl_closed c1445trr_closed
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 10988647497
noncomputable def c1446tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccbfffc003c7f0320cff3f3fc000c03f3cfc3f03ffc
noncomputable def c1446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8fff2fffc8f03e3cfcbf3f2fc3c803f20cfc83ff2
noncomputable def c1446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1446tll c1446tlr
noncomputable def c1446trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc0cf33cfcc0ff30fcf8ff3e3ccfbf33e03cfbff3e
noncomputable def c1446trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf03f3c3fcf3ff3cf3cf3c33ff0cf0cf3ff3cf
noncomputable def c1446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1446trl c1446trr
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1446t⟩
theorem c1446tll_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tll.values = true := by
  decide +kernel
theorem c1446tlr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tlr.values = true := by
  decide +kernel
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1446tll c1446tlr (by decide +kernel) c1446tll_closed c1446tlr_closed
theorem c1446trl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446trl.values = true := by
  decide +kernel
theorem c1446trr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446trr.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1446trl c1446trr (by decide +kernel) c1446trl_closed c1446trr_closed
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 10998247497
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03c43f10fc8cfc00c00f003f0ffc
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f3cf83f3303cf0f
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 11004647497
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f03f83f3fc3c3f230f8ffc00c0cfc03c4f3e
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 12227095497
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23ff00f10334f3000c0c300cc0cfc
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fcc00f303cf0f
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 12227103497
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20cc40f10334cfc00c0c303cc0ffc
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 12227175497
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3ff00f10fc43f000c0c303cc0cfc
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f00cc3f3003fc0f
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 12227183497
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f103f4cfc00c0c303cc0ffc
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fcc00f303cf0f
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 12227191497
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f103f4cfc00c0c303cc0ffc
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fc0f0fcc00f303cf0f
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 14787095497
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c4cfcf3f0ffc0cf0f3c00c3c30f0f3f3c
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff3ffcfc3f33cfcf3f3343f2f0cc3f3
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 14787103497
noncomputable def c1455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c1455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df0340f13ff3ffc00c400d
noncomputable def c1455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1455tll c1455tlr
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3f3cc3f3f0ffc3303c83f23f37f0d3337ccdff37f33
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1455t⟩
theorem c1455tll_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tll.values = true := by
  decide +kernel
theorem c1455tlr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tlr.values = true := by
  decide +kernel
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1455tll c1455tlr (by decide +kernel) c1455tll_closed c1455tlr_closed
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 14787175497
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc3f3f3f43f2f0cfc3f
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 14787183497
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcfc3ff3fc3f20ff4ffdfff7c33
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 16067095497
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13ccf3f33c0cff3f03c000c3f0303c0f0333c
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3fff0f303fcff0333c337f0cd00fc8f0f3
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 16067135497
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccf0fffc3f403f2fc0cc00f1fc0f7f03c000c3f0300cff0f0fd
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 16067151497
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff00fc80ff33c3fff03d000c033fc003c7f032
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 16067183497
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff4f0fdfc3f433fd003c40ff1000c033fc0fff3f03d
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc0ff33c3fcf3ffffff403f203ff43ffd3fff40ff2
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 16067199497
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xf0ff00fc80ff3003c400300cff3f03d
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 17350247497
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8f0f1fc3c4f032f03f033fc000c3c030303f000f1
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3ff303f0c3ff30ff3cf3bf3cefc03833ceccf380ff3
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 17375847497
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3383f2ffcbc0e03c7c3200c0cfc3ff3cf2
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f0fccc3ff0fff3f
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 17388647497
noncomputable def c1465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffffe0fcccfff0fbc320fc8ffc00c0cfc03c7cfe
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1465t⟩
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  decide +kernel
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 17398247497
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffccfff3fc3f3f3fbffef0fc3f203c7c323ff003033f3cfcfff3c3e
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 17404647497
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f83f2f0f80f100c0cfc3ff3c32
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fc3f30ff8ffefffbc3f
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 17407847497
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffffe0fcccfff0fbc320fc8ffc00c0cfc03c7cfe
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 18627095497
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c4cfcf3f0ffc0cf0f3c00c3c30f0f3f3c
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcff3ffcfc3f33cfcf3f3343f2f0cc3f3
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 18627103497
noncomputable def c1470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c1470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df0340f13ff3ffc00c400d
noncomputable def c1470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1470tll c1470tlr
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffff3f3cc3f3f0ffc3303c83f23f37f0d3337ccdff37f33
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1470t⟩
theorem c1470tll_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tll.values = true := by
  decide +kernel
theorem c1470tlr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tlr.values = true := by
  decide +kernel
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1470tll c1470tlr (by decide +kernel) c1470tll_closed c1470tlr_closed
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 18627175497
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c43fc00c3c3033f0ffc
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0fcbc330fcccff
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 18627183497
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f43f133f4ffc00c3c3033f00f1
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc333ff7ffd0fc83f3
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 21187047497
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcfc3ff3fc0f100c0cfc3ff03f2
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 22467063497
noncomputable def c1474tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c400313cff3f3fcc00c7f0fc0cff330fc000c030fc3c3f333fc
noncomputable def c1474tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd003cb33cdfc33433cd3cf3430cdcc334c0cd30037c00df0334f0cd
noncomputable def c1474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1474tll c1474tlr
noncomputable def c1474trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f33cfcfc3f3c0fccc3f30cfccc3f2f0fc803f2303cbc0f2c0fc803f3
noncomputable def c1474trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0fffffccf03ffc0fc3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c1474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c1474trl c1474trr
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1474t⟩
theorem c1474tll_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tll.values = true := by
  decide +kernel
theorem c1474tlr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tlr.values = true := by
  decide +kernel
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1474tll c1474tlr (by decide +kernel) c1474tll_closed c1474tlr_closed
theorem c1474trl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474trl.values = true := by
  decide +kernel
theorem c1474trr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474trr.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c1474trl c1474trr (by decide +kernel) c1474trl_closed c1474trr_closed
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 22467095497
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccdf3f0ffcfff0f3cfcf3c3c00c3c300cf0cfc
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfff3f0fccf3f3cc3f23f37fcdf0cc3f3
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 22467103497
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0fcc0f20fcbc3f33340f10c34ffc00c0cfc00c4fcd
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 22467119497
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc33f0fcfc3ffcfcccd3f34ffc00c0cfc03c43f2
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 22467175497
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc43fc00c03f033f0ffc
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3ff43f20fcccff
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 22467183497
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f33ff43f2f0fc3f133f4ffc00c0cfc03c43fd
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 22467199497
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f0fc83f3f3fc3f133f4ffc00c0cfc03c4ffd
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 23759847497
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33383f23fc80f100c0cfc3ff0cf2
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ffcfff0ff0fcf03ff0ffcff
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 23775847497
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0cfc3f3f0fff3f33380f20fc8ffc00c0cfc03c4fce
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 23788647497
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f83f2f0f80f100c0cfc3ff3c32
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffccfff3fc3f30ff8ffefffbc3f
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 23791847497
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffe0fcfc3f03c43f200c0cfc3ff0cfe
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 23798247497
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc43fc00c03f033f0ffc
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0ff8ffe0fcccff
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 23804647497
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ff83f3f0fc3f233f8ffc00c0cfc03c43fe
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 23807847497
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffffff0fcfc3ff3fc3f233f8ffc00c0cfc03c4ffe
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 25027047497
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f20fccffc00c0cfc03c7c3f
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 710343557
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf1cff0cfc0ff00fc00c303cc3f0ffc
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcc3ce333bcce3f38ffdfff7cfdf0f4cfd0ff43f2
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 726343557
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7cf1fcc40f1ffc4cfc3ff0f3c00c033cfcf3c31
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcfcce0fc8cce3f383fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 729543557
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3dffc7cf13fc7c3d03c4331fcc4ffc00c0cfcf0c4cf1
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcc3ce333bcce3f3bffd03c83fd33f7cfd3ff43f2
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 732743557
noncomputable def c1492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4cfc00c0c3c3cf0ffc
noncomputable def c1492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3dffc4c3df0f7f3d
noncomputable def c1492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1492tll c1492tlr
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffce03cfccefc38cce3f3830e303bc0e0fc8ffdfff40320038f0e
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492tll_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tll.values = true := by
  decide +kernel
theorem c1492tlr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tlr.values = true := by
  decide +kernel
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1492tll c1492tlr (by decide +kernel) c1492tll_closed c1492tlr_closed
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 758343557
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4ffc00c0cfc0ff3ffc
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbffdf3f43fd3ff43f2
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 761543557
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f333fbcfefff43fd3ff43f233f40f1f0f4ffc00c0cfcf0c7cfd
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 764743557
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c3100c0cfc3ff00f1
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfefff43f233f83fe
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 710351557
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff33fc3ff30fc00c303c03f0cfc
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce3f383f20fc4ff10ff4cce
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 4559847577
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03cf03f3800f303fcc003200fc833fc000c0303c003c400ce
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 745463577
noncomputable def c1498tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0037000d3003400f1000c70031c03c4f3fc0cff333fc3c3f000300c3f330fcfc3f3f3fc
noncomputable def c1498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc803f2c0fc8c0f2003cb00f2f03c8f3cd0cf3733cd3c337c0cd0c33730cdfc337f3cd
noncomputable def c1498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1498tll c1498tlr
noncomputable def c1498trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffb3ffe3fffbcffec3ff8cffe0fffbf3feccff8f3fef0ff803fec0ff8c3fe0cff80ffe
noncomputable def c1498trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3fcfcf33f33cfcfc3f3c0fccc3f30cfcc0ff3
noncomputable def c1498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1498trl c1498trr
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1498t⟩
theorem c1498tll_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tll.values = true := by
  decide +kernel
theorem c1498tlr_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tlr.values = true := by
  decide +kernel
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1498tll c1498tlr (by decide +kernel) c1498tll_closed c1498tlr_closed
theorem c1498trl_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498trl.values = true := by
  decide +kernel
theorem c1498trr_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498trr.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1498trl c1498trr (by decide +kernel) c1498trl_closed c1498trr_closed
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 8428647577
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ef3cbf3203c83f203c4cfc3ff0f3c00c033cfcf3c32
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffff83f3f33fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 21228647577
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1f0c8ffc00c0cfc0ff3ffc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc3f333fcffe33fbcfe0ffbffe
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 4591847577
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fecc3fbc03200fc8c0fe0cff000f1000c0f03cfc0f0c032
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00f0cf3c0ff3cc03cf00fcc3ccf0f3fc3f80ffe0c3cff0f3
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 18627095597
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3c0cf3cf000c3c30fcc3ff0
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc33f3cfc3ff00f1
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f3ffcc0f30fcbc33fccfcf3
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 18627103597
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dfff003103c4c0d
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30fcbc33fccffcd3337ccd3f340f2
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffffcfc3ffcffcff
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 18627175597
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00f133f43fc00c3c3033f0ffc
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 18627183597
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd3ff00f100c3c3033f03f1
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fcbc330fcccff
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 771055237
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cd00fc833cdccf34f3cdf033000f1000c3000c3033300f1
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff330fcbc3f203fcfcff3
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 771055257
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cd00fc833cdccf34f3cd003c700f1000c0c0ccf0333000d
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff330fcbc3f203fcfcff3
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 774255277
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fcb33cd3cf37f3cd003c700f1000c0c0ccf033033cd
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff3f0fcb000e03fcfcff3
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 777455277
noncomputable def c1509tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c4300d003c700f10c3c4c0ccf0330000c000c0c030300300031
noncomputable def c1509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cb00f2fcf340032c00c833cdccf3430cd0033700cdcc334f3cd
noncomputable def c1509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1509tll c1509tlr
noncomputable def c1509trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cfc0f3f0f3800f3c03cc03cec0f3bc3f2c0fc8c3f2c0038c3ce
noncomputable def c1509trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3c0fccc3f3f0fcccff3
noncomputable def c1509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1509trl c1509trr
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1509t⟩
theorem c1509tll_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tll.values = true := by
  decide +kernel
theorem c1509tlr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tlr.values = true := by
  decide +kernel
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1509tll c1509tlr (by decide +kernel) c1509tll_closed c1509tlr_closed
theorem c1509trl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trl.values = true := by
  decide +kernel
theorem c1509trr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trr.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1509trl c1509trr (by decide +kernel) c1509trl_closed c1509trr_closed
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 780655277
noncomputable def c1510tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc03c430f1cc3c7c0cc000c0c0303033000f1
noncomputable def c1510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcb03f230fc80032ccf34f3cdfcf3403f2
noncomputable def c1510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1510tll c1510tlr
noncomputable def c1510trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3cef0f3803cec003800cec033b03ce
noncomputable def c1510trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1510trl c1510trr
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1510t⟩
theorem c1510tll_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tll.values = true := by
  decide +kernel
theorem c1510tlr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tlr.values = true := by
  decide +kernel
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1510tll c1510tlr (by decide +kernel) c1510tll_closed c1510tlr_closed
theorem c1510trl_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510trl.values = true := by
  decide +kernel
theorem c1510trr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510trr.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1510trl c1510trr (by decide +kernel) c1510trl_closed c1510trr_closed
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 2) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 790255277
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcf0f0e00f3b000e0cf3403f2c303830f13333000f103cc00030300c0cc30303300cf1
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 796655277
noncomputable def c1512tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc0c3f0f0fc0ccf0303c3c0f0f33c0cf3030cc3c330330c00030300c3c030f30c3cf30
noncomputable def c1512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00d3ffc4300d3cfc4fcf10cfc43ff13c3c400f10c3c4c3cc30330cccc33f303cf1
noncomputable def c1512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c1512tll c1512tlr
noncomputable def c1512trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc303803f2c00380f32330c8c33233cc8c0320cf343fcd0fc34fc0d0cc34f30d3fc340c32
noncomputable def c1512trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3033cc3cf3003cf0fce0ff3830f30cf3803cec0f3b00ce03c3b0f0ec33380fce
noncomputable def c1512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c1512trl c1512trr
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c1512t⟩
theorem c1512tll_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tll.values = true := by
  decide +kernel
theorem c1512tlr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tlr.values = true := by
  decide +kernel
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c1512tll c1512tlr (by decide +kernel) c1512tll_closed c1512tlr_closed
theorem c1512trl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trl.values = true := by
  decide +kernel
theorem c1512trr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trr.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c1512trl c1512trr (by decide +kernel) c1512trl_closed c1512trr_closed
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 806255277
noncomputable def c1513tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cc003c4c0ccf033030cccc0c0000c000c0c0300c0c3000c
noncomputable def c1513tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf37c0cd0cf3733cd0033700cd0c3c730f10c034c0cd
noncomputable def c1513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1513tll c1513tlr
noncomputable def c1513trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff8c03e00ffb03fe30fcbc3f2000c803f2c0fcb003e
noncomputable def c1513trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff3003cf00f303fcfcff3
noncomputable def c1513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c1513trl c1513trr
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1513t⟩
theorem c1513tll_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tll.values = true := by
  decide +kernel
theorem c1513tlr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tlr.values = true := by
  decide +kernel
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1513tll c1513tlr (by decide +kernel) c1513tll_closed c1513tlr_closed
theorem c1513trl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513trl.values = true := by
  decide +kernel
theorem c1513trr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513trr.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c1513trl c1513trr (by decide +kernel) c1513trl_closed c1513trr_closed
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 809455277
noncomputable def c1514tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c400f1c03c430f130333c0cc000c0c030300303031
noncomputable def c1514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f23cf37f3cdc00c833cdcc03430cdcc33733cd
noncomputable def c1514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1514tll c1514tlr
noncomputable def c1514trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fe00ffb03fe30ff800fe30fcbc3f2c00fb00fe
noncomputable def c1514trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f03cc0ff3c3fcfcff3
noncomputable def c1514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1514trl c1514trr
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1514t⟩
theorem c1514tll_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tll.values = true := by
  decide +kernel
theorem c1514tlr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tlr.values = true := by
  decide +kernel
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1514tll c1514tlr (by decide +kernel) c1514tll_closed c1514tlr_closed
theorem c1514trl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514trl.values = true := by
  decide +kernel
theorem c1514trr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514trr.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1514trl c1514trr (by decide +kernel) c1514trl_closed c1514trr_closed
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 822255277
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc4c3cc33f3000f103fc0cff0000c0c0f030fc0c0cc
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf03fe03ffb0ffe03fcb003e0cf343fcd00fcb00fe
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 831855277
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cdfcf3730f1cc03433cdf033000f1000c0c0303033030f1
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff30ffcf3ff3f0ff8c0f3c00f803fe30ffbc0f3
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 2051055297
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fcb33cd3cf37f3cd003c700f1000c0c0ccf033033cd
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003f3ff33ffcffff333fcfcff3f0fc80ff3c3fcc3ff3
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 22531055297
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf34c3f103fc4cff133f3000f1000c0c0cc30f30c0f1
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fff00ffc0ffc0fff0ffc80ff300fc833f203fcb003f
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 771055337
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f343f203373cc03c4ccdcc3300c0c30f3000c0c3000330cc
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 774255357
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc70cccf3030c00c000cc03330c
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20338fcd3cc40f133340f2
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 777455357
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31cc330cccf303f000c033003c300c
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f343f2033830d03c43f10034ccd
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 780655357
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c4ff13cc73cc30c40f1cc333f0c03333000c3030c3c30cc
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0ce003830e0f3833203c8fcd3c34ccd00c83f2
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 790255357
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3383f33f340f133343f230c70cccf3300c00c0330cc30f31
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 793455357
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc80ce3f340f133340f20cc73cc30c730c00c300cc330f31
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 796655357
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc40f1c3333cc30c73f0c03333000c3030c3c330c
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc3f203383ce3334fcd3fc4c0d3c34332
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 799855357
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc70cc00c300ccc333cc
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce0ccc3f23fc4ccd3f340ce
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 806255357
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf30f0cc330c0c00c0330c03330c
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f203f8ccd3cc40f10034fcd
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 809455357
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc730cc3333ccc3c33f000c3030ccc300c
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f203f83fe3c34ccd33c4ff13034fcd
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 822255357
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30fc80fe33340f10fc4fcd30c70cccf3300c00c03f0cc30f31
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 825455357
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f33f343f133343f23cc73cc30c730c00c300cc3300f1
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 828655357
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccfcd03c4ccd0fcb3cc30c730c00c300cc330f31
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 831855357
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccfcd03c4ccd0fcb3cc30c730c00c300cc330f31
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 3331055377
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cc330cccf303f000c033003c300c
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc83f20fccfcd003430d3334c32
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 8451055377
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0cf3cc8fcd30c83f203c70cccf3300c00c0330cc30ccd
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 9731055377
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0fc83f33cc8fcd30c80f203c73cc0cc730c00c300cc330ccd
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 21251055377
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fc83f330c8ccd3f34f3203c70cccf3300c00c03f0cc303f1
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 22531055377
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff3cc8fcd30c83f20fc73cc03c730c00c300cc330ccd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 23811055377
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcf323f34c320fcb3cc03c730c00c300cc330ccd
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 25091055377
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcf323f34c320fcb3cc03c730c00c300cc330ccd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 774255397
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc333ccccce3f343f23f3bff103c7cf1cf30030c0330ccf0c4ccd
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 777455397
noncomputable def c1541tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003700f13c3c7f0f1f03333031000c3000c3033000f1
noncomputable def c1541tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f200fcb03f230fc8f3cdf033433cdccf37f3cd
noncomputable def c1541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1541tll c1541tlr
noncomputable def c1541trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333300cfc0330ccccf3cef033833ceccf3bf3ce
noncomputable def c1541trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcccc0ff3c3fcfcff3
noncomputable def c1541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1541trl c1541trr
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1541t⟩
theorem c1541tll_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tll.values = true := by
  decide +kernel
theorem c1541tlr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tlr.values = true := by
  decide +kernel
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1541tll c1541tlr (by decide +kernel) c1541tll_closed c1541tlr_closed
theorem c1541trl_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541trl.values = true := by
  decide +kernel
theorem c1541trr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541trr.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1541trl c1541trr (by decide +kernel) c1541trl_closed c1541trr_closed
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 2) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 780655397
noncomputable def c1542tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03433cdcc3c4f0f1fc3c400f1c03c4c0cc000c0c030f033030f1
noncomputable def c1542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcec033bc3f20003b000e00fcb03f23cf37f3cd000c8c3f2
noncomputable def c1542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1542tll c1542tlr
noncomputable def c1542trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccf33ce3cf3bf3ce30f3bc3cef033803cec0f3833ce
noncomputable def c1542trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3fcccc00f3c03cccff3
noncomputable def c1542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1542trl c1542trr
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1542t⟩
theorem c1542tll_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tll.values = true := by
  decide +kernel
theorem c1542tlr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tlr.values = true := by
  decide +kernel
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1542tll c1542tlr (by decide +kernel) c1542tll_closed c1542tlr_closed
theorem c1542trl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542trl.values = true := by
  decide +kernel
theorem c1542trr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542trr.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1542trl c1542trr (by decide +kernel) c1542trl_closed c1542trr_closed
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 790255397
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc40f130c7c313cc730cc33300c00c03300c333cc
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fccfce00ccc330fc80ceffc4ccd3f34cce
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 793455397
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c7cf1c0330cc00c00f00fc33cc
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f38c333ccc3f20c34ccd3f34cce
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 796655397
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff133c7cf1fcc73ccf0c40f1cc333f0c03333000c3030c3c30cc
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccc0f33f38cce0f38c330fc80320cc8ccd3034f0d3f3430e
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 809455397
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf337ff133c7cf1f0373ccf0c700c00c3030c3300f1
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccc3f330cfc333ccc3fe3ff8cfeff343f2f3fbffe
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 822255397
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c3103c4cf1c3303cc00c03f0c0333cc
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fccffe30cc3330fc8cfeffc4ccd3f343fe
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 825455397
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c43cccf300cc00c300cc333c31
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf330fccffe30cc3330fc8cfe33343cd3f343fe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 828655397
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc40f1f3c73cc00c300cc333c31
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccc3fe3f343f233f8ffe
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 771055437
noncomputable def c1550tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f3003c300f0f030000c03030cc0c0003c
noncomputable def c1550tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc334c0cdf033400cdf03f000f1c03c700cd
noncomputable def c1550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1550tll c1550tlr
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcfc3f2c0fc8c3f2fcf3433cdccf34f3cd00fc80ff3
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1550t⟩
theorem c1550tll_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tll.values = true := by
  decide +kernel
theorem c1550tlr_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tlr.values = true := by
  decide +kernel
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1550tll c1550tlr (by decide +kernel) c1550tll_closed c1550tlr_closed
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 774255457
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3733cd3cf37300dcc3c4300d0cf3700f1f03f000f1c03f00030300c000fc303f030f1
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3f0f3b03ce30f3bc3f2c0fc8c3f200f380ff3
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 777455457
noncomputable def c1552tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f10c0c400f1c03c4c0fc000c0c030000f3c0fc
noncomputable def c1552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3733cd3cf3700cd00037300d0033433cd
noncomputable def c1552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1552tll c1552tlr
noncomputable def c1552trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3803cec0f3800cec0fc8c3f2f0fcb00ce
noncomputable def c1552trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c1552trl c1552trr
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1552t⟩
theorem c1552tll_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tll.values = true := by
  decide +kernel
theorem c1552tlr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tlr.values = true := by
  decide +kernel
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1552tll c1552tlr (by decide +kernel) c1552tll_closed c1552tlr_closed
theorem c1552trl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trl.values = true := by
  decide +kernel
theorem c1552trr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552trr.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c1552trl c1552trr (by decide +kernel) c1552trl_closed c1552trr_closed
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
