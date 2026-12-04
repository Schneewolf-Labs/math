import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c1510M : Machine 4 := unpackMachine4 1032741347
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc33fcf733d3cf4c32f3c703133c7ccc0000ccc00c433d
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 1039141347
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f03b033fcf433d3cf4c3233c7ccc00c7cc00000cc03333cf1
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 1045541347
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c4c31f0c4cf13333ccc0000c0cf030031
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330cbc32f038f3d30f7c3d0cf7f3d
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 1048741347
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc32f03bf3d0cf4f3d30c8c3d33c7cf100c40003333cccf0c7c3d
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 1061541347
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c3133c7ccc0003c003330031
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc32f0fbf3df0f433d3cf4c32
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 1064741347
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3330c8f3dfcf7c32f3c7c3133c7ccc0000ccc00c433d
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 1067941347
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0ccc323cf7f3df0c8cf1f3c7ccc0000ccc00c433d
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 1071141347
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc333cf7f3d30c8cf1f3c7ccc0000ccc00c433d
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 1077541347
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc32f0f8cf10000ccc00c433d
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 1080741347
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c40310000cccf333c31
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc32f0fbcfd3cf7f3d33f4c32
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 3586349347
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f33cbf3d30cbcf2ccf70310cf7ccc0000ccc00c4f3d
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 4866349347
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc73313333ccc00000ccc330031
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcf230cfc33c0c8c32ccf4f3dfcf4cf2
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 16386349347
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33c8c32f0cbcf23cf7c310cf7ccc0000ccc00c7f3d
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 17666349347
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccf230cbc32f3c833d3cf7ccc0000ccc00c7f3d
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 3586357347
noncomputable def c1524tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f333cc3f30ccc00000ccc333ccc
noncomputable def c1524tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dc0f433dccf4f31c0c4331ccc7f31
noncomputable def c1524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1524tll c1524tlr
noncomputable def c1524trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333fcbff230cccf2c3f73fd30cbcf2
noncomputable def c1524trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ff3ccff3ffcfc0f
noncomputable def c1524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1524trl c1524trr
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1524t⟩
theorem c1524tll_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tll.values = true := by
  decide +kernel
theorem c1524tlr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tlr.values = true := by
  decide +kernel
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1524tll c1524tlr (by decide +kernel) c1524tll_closed c1524tlr_closed
theorem c1524trl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524trl.values = true := by
  decide +kernel
theorem c1524trr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524trr.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1524trl c1524trr (by decide +kernel) c1524trl_closed c1524trr_closed
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 16386357347
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf7c3df0c43310cf4fccff33ccc0000ccc0f30031
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffff3f3ccff3f0fcff2f0cfc32fff4c3233c8cf3
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 4866373347
noncomputable def c1526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3330ccccf033030cccc330fcc0ff3003cc0000000cc0cf300c0cc
noncomputable def c1526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf4c33dcccc4f331fccc4003100cc4fccc0f3333cccff3303331
noncomputable def c1526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249036) c1526tll c1526tlr
noncomputable def c1526trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cbf0f2303cbc0f20c3c8c032f00c8f33d0ccf7333dfccf43032
noncomputable def c1526trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30f3c03ff00fccc3f30333c0ccfcf2f33c83cf2ff3cb300f
noncomputable def c1526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1526trl c1526trr
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1526t⟩
theorem c1526tll_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tll.values = true := by
  decide +kernel
theorem c1526tlr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tlr.values = true := by
  decide +kernel
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249036) c1526tll c1526tlr (by decide +kernel) c1526tll_closed c1526tlr_closed
theorem c1526trl_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526trl.values = true := by
  decide +kernel
theorem c1526trr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526trr.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1526trl c1526trr (by decide +kernel) c1526trl_closed c1526trr_closed
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 17666373347
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d0ccf400313f333fccc00cc7f0cc0333030cc000000cc03c3303ccc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfcf03f3c0cff033fc0fff0f20f3cbf032fccf430320c3cbfcf2
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 1032781347
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf13f3c7c0f1033c43cf1000c4c0310000030cccc330c0f1
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc330e3cc3bf30e0c0cb303200cf4c33df0cf7300e
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 1039181347
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc80f10cf4c323330fcc0000cc03f00031
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3c3cfcf3cfcf3333c3b033f0cff33
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 1045581347
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38f32303bc330cf403103c4ccc000000c3f30c32
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 1048781347
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38f32303bc330cf40f100f4fcc0000ccc00c4c32
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 1061581347
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1ff33ccc3f30031fc33fc0f033f000003c00f300ccc
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3333f8ffefcccf3230f80fd0cf4f3d30c8f3e
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 1064781347
noncomputable def c1533tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c4f0f1fc3c40cf1fc33000310000030cc3c333f031
noncomputable def c1533tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f7f33d0c3f4f0fd00cf4333d00fc40ff13c0f4f33d
noncomputable def c1533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1533tll c1533tlr
noncomputable def c1533trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff40ffd0fff4fffd0cff4f3fd3f3f7fcfd00ff7f3fd
noncomputable def c1533trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc33fe0fff8f033fccf830fefc0cbf03e0ccf83cfe
noncomputable def c1533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1533trl c1533trr
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1533t⟩
theorem c1533tll_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tll.values = true := by
  decide +kernel
theorem c1533tlr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tlr.values = true := by
  decide +kernel
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1533tll c1533tlr (by decide +kernel) c1533tll_closed c1533tlr_closed
theorem c1533trl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trl.values = true := by
  decide +kernel
theorem c1533trr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533trr.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1533trl c1533trr (by decide +kernel) c1533trl_closed c1533trr_closed
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 1071181347
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3330c80f10cf4fcc0000ccc00c4f32
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 1080781347
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc433d03f40310000ccc3f300f1
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccfe3cc8c3e3cf8ffe
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 4866389347
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c8c032f00c8c33dfccc4033df0cf73331000c433310c330000030333c0cccc330f331
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30f0cc3cf30fcc03f30333c0cff00f3f3c83cf2cf3cbf0f2f03c8f0f2033cbfcf2
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 6146389347
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c833d30c8f323330fcc0000cc03f00031
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fcfcfff3303f0f3f0cf333fccfcf3
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 8706389347
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffccc0f2f0cfcf330c80310cf4ccc000000c3f30f32
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 9986389347
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffccc0f2f0cfcf330c803d0cf4fcc0000ccc00c4f32
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 12546389347
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff230c8f3203c80310cc4ccc00000c03f3033d
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 18946389347
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff33cc833d30c8fcc0000ccc00c40f2
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 21506389347
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c833d30c8f323f3003100000cc3330331
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcffffccc3ff0cff33f3cfc3f
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 22786389347
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203f43fd30c80310000ccc3f3033d
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffcf30fcbc33fccfff3
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 25346389347
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2f0cc0f230c8f3233c80310cc4ccc00003c03f3033d
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff3f3cc3f330fff3f
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 3586397347
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33d03cc7c03d00cf433cc0000003c00c3300031
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf033ccfcf33c33cf033f3cf430320cfc8f0f3
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 16386397347
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fcfcff3c0cc30320cfc80cf300cf40f31fc0f430cc0000003c0000c7f33d
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 3589445367
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313333ccc00000c0c300031
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3c3bf0ef0cc30e30c8cf2f3cb30e
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 12549445367
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc330c38033003c33130c8ccc00000c000c4cf2
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 16389445367
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c7c310cc4ccc00000c0c303ccc
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3c3bf0ef0cfcf230cbc3233c830e
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 25349445367
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc4c3233c8ccc00000c00f00031
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 1032645367
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e0c3b30ec0c40f10000ccc00c4c32
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 3595845367
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c30ecc3bc33c0c4c320000ccc00c40f2
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 12555845367
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cc30e00cc00f03c833130c8ccc00000c000c4cf2
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 16395845367
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fff0ef0cf30ec3c830e3c3bc32f0c4c3200c40003333cccc0c40f2
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 25355845367
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80f233c83f200c433100003c03330c32
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 8719045367
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c3200c43313cc8f0c33303c000000c03030fcc
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fcfff3fc3ff3303cfc330c380330ccfcf3
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 12559045367
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e00cccf230c8f323fc8fcc00c43c000000c03330331
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003fcf3fccc0f30fccc0f
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 21519045367
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc0f30c3bc330fcccf20cc4c323f300000f00ccc00c4ff2
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 24079045367
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338cf23fc830e00c433100003c03330c32
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffc3ffcffcfff03ff0cc0f30fcfc3f
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 25359045367
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e30c8cf23fc803100003c03330331
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff03cc3f3f0ffcff
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 1045445367
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffcc30ef0cff3300c4c320000ccc3f30f32
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 1048645367
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffcc30ef0cff3300c4c320000ccc3f30f32
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 2335045367
noncomputable def c1563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3333c0c03330ccc000c000030000c030c0
noncomputable def c1563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31ff30031f3333cc3f30c31
noncomputable def c1563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1563tll c1563tlr
noncomputable def c1563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3bff20c38f0e33cbcf2f0c8f32fcc8ff2
noncomputable def c1563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccfffcc00ff0cff33f3ccc0f
noncomputable def c1563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1563trl c1563trr
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563tll_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tll.values = true := by
  decide +kernel
theorem c1563tlr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tlr.values = true := by
  decide +kernel
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1563tll c1563tlr (by decide +kernel) c1563tll_closed c1563tlr_closed
theorem c1563trl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563trl.values = true := by
  decide +kernel
theorem c1563trr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563trr.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1563trl c1563trr (by decide +kernel) c1563trl_closed c1563trr_closed
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 3615045367
noncomputable def c1564tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22815d27075e0d1b49c1d78349b680000a04002800982c0000000040000041c91006d0a0026070002c1d782c
noncomputable def c1564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26da0130716000a0001628002c1c958a000004c1c5a6da3af09b92ae804c26e66da01309b92ae8ebc26e5b428000382
noncomputable def c1564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59908737) c1564tll c1564tlr
noncomputable def c1564trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x260e4839b68ebc1d3a85380004830156000120db49c1d76c25d260025b09b4980096c25d27075db08aba3af074e
noncomputable def c1564trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa4db783a97e936de0ebd3a4da983a97e936a60ebd3a4da000289c055a60ea270157783a89c055de0ebd3
noncomputable def c1564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98624643) c1564trl c1564trr
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61802262) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x83aeebc00985e0e4c1d07240048000), (unpackWindows 9 3 5 0x4db42ae8da4d749d26d0156da140028000), c1564t⟩
theorem c1564tll_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tll.values = true := by
  decide +kernel
theorem c1564tlr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tlr.values = true := by
  decide +kernel
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59908737) c1564tll c1564tlr (by decide +kernel) c1564tll_closed c1564tlr_closed
theorem c1564trl_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564trl.values = true := by
  decide +kernel
theorem c1564trr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564trr.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98624643) c1564trl c1564trr (by decide +kernel) c1564trl_closed c1564trr_closed
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 2) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61802262) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 4895045367
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5b2a2e000b272562800001327160000d6c8e0800000022810000e488a04002800058a015696b65b0abc012d95c0020d6b657000035ad91c0000000040000049c9100000a00264b000035ad96c
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xdb5ad6cb000ed6b5b2c10bb5ad6cb042e96b5b2cabd812d6cb000e96b5b2c00da5ad6cb0156993b09c000264e4830000d95205c055a5b2de20000d6cb70800835b2bd20156000120d78b80096cb
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737661889466) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35b202649939ad6a5ad025b27240048000), (unpackWindows 5 3 5 0x1578002002ac0028000), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737661889466) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 8735045367
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c323c30ccc00000c03030fcc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ff0cff33003830e00cfcf3
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 11295045367
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e33c8ff20cc803230c8f3200c43cc3f300cc00000c03330331
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf003cff3ffcfc0f33ccf33fcccc333c38033f0cfcf3
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 12575045367
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20c38c323cc8cf23f3003100000c03330331
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 16415045367
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001628002c1c958a2aea04c26e66db81309b96d4a0000e0a6da800028100000008a05b52800981c0000000040000041c9100000a00260b00003922281
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b36a60ebd7bcda983af5eb368000aa7bcda0002a9c055a60eaa7a94e000120c05580004839b6a04c1c5975980096c26de60025b08000260e483
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1246998) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1304c1d07240048000), (unpackWindows 11 3 5 0x136de6da95756de6bacef36d66d0156da940028000), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1246998) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 17695045367
noncomputable def c1570tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7fcc00c7ccc00000c03330fcc
noncomputable def c1570tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf038ff2ffc8cf2f0c8f32fccbcf2
noncomputable def c1570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1570tll c1570tlr
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3f00fcc3f3cffcf3f0cff33ff38f0efc3bcce00cfff3
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1570t⟩
theorem c1570tll_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tll.values = true := by
  decide +kernel
theorem c1570tlr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tlr.values = true := by
  decide +kernel
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1570tll c1570tlr (by decide +kernel) c1570tll_closed c1570tlr_closed
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 18975045367
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc38cf23fc83320cc4c323ccbfcc0f30fcc333000003000ccf330031
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcc3fffcc03ff0ffcf3fccccf3f0cff0e00ccc333cccff3
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 21535045367
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf23f3003100000c03330331
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf300cfc33fccfff3
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 24095045367
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338cce3fc80f233c830e30c80310cc4ccc00000c03f30f32
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcffcf3ffcc33300cfc33fcccc3f
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 25375045367
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc830e30c8f3233c8fcc00c43c000000c03330331
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3f0cff330fcff3f
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 1061461367
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c330cfb33e30c830dcc34c3e03c4031c0c4cc00003c003330c0d
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 1061493367
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf320cfbf330c34fcc00c4fc00000cc03330c32
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 1061501367
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf320cfbf330c34fcc00c4fc00000cc03330c32
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 1061541367
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf130f4031f0c4cf1f300ccc0003c003303ccc
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33e3cfbf3e30cbc320cf4f3dfcf7c3e
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 1064645367
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cfbc32f0f8f3ef3c7c3133c7ccc0000ccc00c4c32
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 3627845367
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f3cf833eccfbf3e33cb03130cbccc0000ccc00c7cf2
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 12587845367
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc330cf8033003c33130c8ccc00000c000c4cf2
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 16427845367
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3cfbcf20cfbf3ef0cbc3130cbccc0000ccc00c4cf2
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 25387845367
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c03330331
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 2357445367
noncomputable def c1584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc333300ccc300cc03030c00003000cc033c0
noncomputable def c1584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31ff300310f333cc3f30c31
noncomputable def c1584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1584tll c1584tlr
noncomputable def c1584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8ff2ffc833efcc8cf2f0c83323ccbcf2
noncomputable def c1584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccff3ccff3f0cff3333cfff3
noncomputable def c1584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1584trl c1584trr
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1584t⟩
theorem c1584tll_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tll.values = true := by
  decide +kernel
theorem c1584tlr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tlr.values = true := by
  decide +kernel
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1584tll c1584tlr (by decide +kernel) c1584tll_closed c1584tlr_closed
theorem c1584trl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584trl.values = true := by
  decide +kernel
theorem c1584trr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584trr.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1584trl c1584trr (by decide +kernel) c1584trl_closed c1584trr_closed
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 3637445367
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x14bc0e080003df438200014988a04055836fa7400000008a04abc00096d1000a00268b00005defa1c00014bbe8700003e978140000000040000026931000000f7be870abc001b834
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ddef7d3000f4bbdf4c0558134c4f000efa5df0cabe801b7c3000ef7bdf4c002edf4bae01560dc3b880000134996000a0001628002a69358a5e1a00036980558000483
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98517890) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x6df4bedf402689a4c1b7d2efbbdef7bc0048000), (unpackWindows 4 3 5 0x2af002ac0028000), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98517890) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 8757445367
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c323c30ccc00000c03030fcc
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf300f833ef0cfff3
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 11317445367
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc83320cc4c323cc83cc3f300cc00000c03330031
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3ccf3f3cfc330cf8f3efcccff3
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 12597445367
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20cf8c323cc8cf23f3003100000c03330331
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 16437445367
noncomputable def c1589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3300ccc0f330f0cc000000cc00c333f0cc
noncomputable def c1589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cbf0f1ff3c7f03100f300fcc000c40331
noncomputable def c1589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c1589tll c1589tlr
noncomputable def c1589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8033e0ccf83cf200cc80f320c3cbf03e
noncomputable def c1589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccfc3ff33c0fc3cf33c0cff0330c3cc33f3
noncomputable def c1589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c1589trl c1589trr
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1589t⟩
theorem c1589tll_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tll.values = true := by
  decide +kernel
theorem c1589tlr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tlr.values = true := by
  decide +kernel
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c1589tll c1589tlr (by decide +kernel) c1589tll_closed c1589tlr_closed
theorem c1589trl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trl.values = true := by
  decide +kernel
theorem c1589trr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589trr.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c1589trl c1589trr (by decide +kernel) c1589trl_closed c1589trr_closed
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 17717445367
noncomputable def c1590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00000c00333ccc
noncomputable def c1590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320cc4c32f0c8f32
noncomputable def c1590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1590tll c1590tlr
noncomputable def c1590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefff8f3effcbc3e0cfbf3e
noncomputable def c1590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff333cfcf33fcfc3f
noncomputable def c1590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1590trl c1590trr
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1590t⟩
theorem c1590tll_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tll.values = true := by
  decide +kernel
theorem c1590tlr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tlr.values = true := by
  decide +kernel
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1590tll c1590tlr (by decide +kernel) c1590tll_closed c1590tlr_closed
theorem c1590trl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590trl.values = true := by
  decide +kernel
theorem c1590trr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590trr.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1590trl c1590trr (by decide +kernel) c1590trl_closed c1590trr_closed
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 18997445367
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc8cf230c80310cc43323f33ccc0f300cc00000c03333fcc
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f3fcfff3fcfff3333cff3e0cf8f3ef0cfcf3
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 21557445367
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc4c323cc8fcc00000c03330031
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf30cfbc33fccfff3
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 24117445367
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff230c83323cc8fcc00c4ccc00000c00f30331
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfccf3f3cfc3333f8ffefcccff3
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 25397445367
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc833e30c8f3233c8fcc00c43c000000c03330331
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 1080661367
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf8f0330c0f80ccd0c0c8033e00c340cf10003400310000030cc003c400cd
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 2) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 1080693367
noncomputable def c1596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e30f833ef0ccc3203c40cd3f300000c00ccc00c4f32
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1596t⟩
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  decide +kernel
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 1080741367
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf4f0fd0ccf40cf1fc0f4f33d3c3c40031fc0c4f0cc0000030ccfc333f0f1
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0ccf33e00cf8333efccf83032fc0c8fcfd033f43cfdff3f7f03e
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 2) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 12603845367
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc833e3cc80f233c80310cc4ccc00000c03f30c32
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 25403845367
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ef0cccf23cc80f23fc80310cc4ccc00003c03f30c32
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff3f3cc3f330fff3f
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 2367045367
noncomputable def c1600tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cc333330cc03030c03303c0cf033000003000c30000c
noncomputable def c1600tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c320cc4f31fcc403130c4fcc0f333ccff33c31
noncomputable def c1600tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1600tll c1600tlr
noncomputable def c1600trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330cf8f3efcfbcf23fcbf320cc8f3233cbff2
noncomputable def c1600trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcffc3c0cf333cff3ffcccf3fccc0f3f3cfc0f
noncomputable def c1600tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1600trl c1600trr
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1600t⟩
theorem c1600tll_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tll.values = true := by
  decide +kernel
theorem c1600tlr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tlr.values = true := by
  decide +kernel
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1600tll c1600tlr (by decide +kernel) c1600tll_closed c1600tlr_closed
theorem c1600trl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trl.values = true := by
  decide +kernel
theorem c1600trr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600trr.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1600trl c1600trr (by decide +kernel) c1600trl_closed c1600trr_closed
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 4927045367
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03e03cc430320cfc833cc0000003c00c3300031
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf033ccfcf33c33cf033f0cf80f3ef3cf8f0f3
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 2) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 8767045367
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c80310cc4c323c30ccc00003c03030fcc
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ffccc0f300f833ef0cfcf3
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 11327045367
noncomputable def c1603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff230f8f3230c833233c8fcc00c4ccc00003c00f30331
noncomputable def c1603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3ff0fffcfc0f033ccf3f3cff333cfbc3303ccff3
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  decide +kernel
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 12607045367
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc833e30c8f3233c8fcc00c43c000000c03330331
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003c0f3f0cff33f3ccc0f
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 15167045367
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3203cc430320f333f30c0c33000313f033f00c0f030300c0000003c03c033fc0c
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fcfcff003fc00f3033cc30ff3f0cc033e3c0ccf03e000f8303e3f0f8f333
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 17727045367
noncomputable def c1606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7fcc00c7ccc00003c03330fcc
noncomputable def c1606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffc8cf2f0c8f32fccbcf2
noncomputable def c1606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1606tll c1606tlr
noncomputable def c1606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccfcfe0cf8f3efcfbffe
noncomputable def c1606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c1606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1606trl c1606trr
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1606t⟩
theorem c1606tll_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tll.values = true := by
  decide +kernel
theorem c1606tlr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tlr.values = true := by
  decide +kernel
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1606tll c1606tlr (by decide +kernel) c1606tll_closed c1606tlr_closed
theorem c1606trl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606trl.values = true := by
  decide +kernel
theorem c1606trr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606trr.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1606trl c1606trr (by decide +kernel) c1606trl_closed c1606trr_closed
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 19007045367
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf8f3e33c8c323cc8ff200c4fccff30ccc00003c0f330331
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc0ff3cfff3f33ffff330fc0f3f0cff33f3cfc3f
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 21567045367
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf23f3003100003c03330331
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf3f0cff3303cfff3
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 24127045367
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f83fe3fc8cf20fc833e30c80310cc4ccc00003c03f30f32
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3f3ffcc0f3f0cff33f3cfc3f
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 25407045367
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfbc333cc8cf23fc80310cc4ccc00003c03f30c32
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3f03cfcf30fcff3f
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 2306245387
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc403130c7c31c300ccc00030000303ccc
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f33cbcf2fcc4c32f0cbc33
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 3589445387
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0c4c31f0c7ccc00030003330031
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc3330cbc32303830f
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 3592645387
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc0ef0cc30fc0c40f10000ccc00c4c32
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 3611845387
noncomputable def c1614tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5902d55c12a700b5570400700075c100000008a0400040e2281001c0b557040005ad586c000b6b561b0002800782400000000400000560710000000b561b0054dad586c
noncomputable def c1614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1656b598b8a9c5ad662e01640b598b8a9c02d662e001d6b598b80e58000b1e001c00598b8002800048a01656b55704a9c5ad55c1000b581d22800702d662e
noncomputable def c1614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974293953) c1614tll c1614tlr
noncomputable def c1614trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4e176b5ad58054daccde24e160b5ad580e5dad6b562c976b5ad593858016b5603960b5ad580e58016b5600016b336e8002daccdca2c96005ad58b2582d6b56
noncomputable def c1614trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1776b5aacca9ddad6ab301760b5aacca9d82d6ab300376b5aacc002dab09270036005aacc0005ab071700016ac0e0c00000f071701536ac307c00d82d6ab3
noncomputable def c1614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796931) c1614trl c1614trr
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936250) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ad605ac005ad6a82d5b561581c0038000), (unpackWindows 6 3 5 0xa9c00b2001c02a40028000), c1614t⟩
theorem c1614tll_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tll.values = true := by
  decide +kernel
theorem c1614tlr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tlr.values = true := by
  decide +kernel
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974293953) c1614tll c1614tlr (by decide +kernel) c1614tll_closed c1614tlr_closed
theorem c1614trl_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trl.values = true := by
  decide +kernel
theorem c1614trr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614trr.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796931) c1614trl c1614trr (by decide +kernel) c1614trl_closed c1614trr_closed
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 2) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936250) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 3615045387
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f303bc33003c0f10000ccc00c4c32
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 3624645387
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3fc33f0c8c3e0c3f0f1f0c40f100c40003333cccc0c4c32
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 3627845387
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff0cfc3230f830fc3c703103c7ccc0000ccc00c4c32
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 3631045387
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3ef0cc0f10000ccc00c4c32
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 3637445387
noncomputable def c1619tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a040003322281001c00558b00074d9562c001d56558b0a9b001362c2a6d364d8b00028007824000000004000005599100000b3666090a9b559362c
noncomputable def c1619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb56652280e58000a9e001d5665704002800048a000b3665228a9b55955b1001c001d704a9b00155b12a6d364d6c4a9b55935b12a6d36556c40074d995c1
noncomputable def c1619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728802342321) c1619tll c1619tlr
noncomputable def c1619trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x396c9b2b980e582acae64d960ab2759365b2ac9d6039609b2b9936580009d64d9609b275936582ac9ce4d9609b2739365b26c9ce4d96cab2739365b26c9d6
noncomputable def c1619trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5482acb670152cab2d9c054b26ccdb015209b2d9c054b26cb6700000ab32ec00032accbb01520000e0c00000f07170000ccc1c5c054826ccdb
noncomputable def c1619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61659073254) c1619trl c1619trr
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1332916259278) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2acccd99ab2b365400ad5939b26004d95602ac64d809b00038000), (unpackWindows 5 3 5 0x1536001c02a40028000), c1619t⟩
theorem c1619tll_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619tll.values = true := by
  decide +kernel
theorem c1619tlr_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619tlr.values = true := by
  decide +kernel
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728802342321) c1619tll c1619tlr (by decide +kernel) c1619tll_closed c1619tlr_closed
theorem c1619trl_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619trl.values = true := by
  decide +kernel
theorem c1619trr_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619trr.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61659073254) c1619trl c1619trr (by decide +kernel) c1619trl_closed c1619trr_closed
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 2) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1332916259278) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 4866245387
noncomputable def c1620tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x736558560d24d95615834001d58560d1cd92615834936498560d0ab95615834001c98560d0002800982c000b58560b1cd9000981c00000000400000561510093640026070ab92615834
noncomputable def c1620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xab926156c273649855b0a4d900096c22ae40025b09cd900096c2001c9855b08002a61558a000b585562a4d9000038200010a88a05cd90000382000a000162800700096c2
noncomputable def c1620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1620tll c1620tlr
noncomputable def c1620trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x42b0abb039a04c2b2d726800092700010ac1c5c0e680009276c9a000249db2380004830156000120dcd956156c2001d5855b08ab956156c293655855b080000130717
noncomputable def c1620trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1726c2b09576c9b0ac255c055c2b09575c9a04c255db268130957039b0ac255db26c2b0acb015604c255c0e6c2b0acb6c9a04c2b2c055c2b0acb5c9b0ac2b2c0e68130957
noncomputable def c1620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590883977931) c1620trl c1620trr
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532191590082) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b0aa615856004c00048000), (unpackWindows 10 3 5 0x24d939b22ae40039b26ae4d039a02ac0028000), c1620t⟩
theorem c1620tll_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tll.values = true := by
  decide +kernel
theorem c1620tlr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tlr.values = true := by
  decide +kernel
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1620tll c1620tlr (by decide +kernel) c1620tll_closed c1620tlr_closed
theorem c1620trl_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trl.values = true := by
  decide +kernel
theorem c1620trr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620trr.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590883977931) c1620trl c1620trr (by decide +kernel) c1620trl_closed c1620trr_closed
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 2) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532191590082) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 8706245387
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf300c4c320000ccc3f30f32
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 9986245387
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff30c3fc33fccfcf300c4c320000ccc3f30f32
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 11269445387
noncomputable def c1623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc3f333c00330ccccc000c000030000c030c0
noncomputable def c1623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc803230cbc320cc4f3100c4c31f0c7f31
noncomputable def c1623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1623tll c1623tlr
noncomputable def c1623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfc0e3c3bf0effc800e33cbcf23fc8c0e
noncomputable def c1623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccfffcfc0f3ccff33f3cc30f
noncomputable def c1623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1623trl c1623trr
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623tll_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tll.values = true := by
  decide +kernel
theorem c1623tlr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tlr.values = true := by
  decide +kernel
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1623tll c1623tlr (by decide +kernel) c1623tll_closed c1623tlr_closed
theorem c1623trl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trl.values = true := by
  decide +kernel
theorem c1623trr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trr.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1623trl c1623trr (by decide +kernel) c1623trl_closed c1623trr_closed
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 11272645387
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0c80c320f0c8303200cc4c331cc0c800310f3333ccccc33000000330030cc03330c031
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30f00c3cc30f3cccc03330ccccf00fcf03b300e0f03b3cf2cc3c83cf20c038f033
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 11275845387
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f230cc8cf320c0c80331300c80c3233f300ccc30f30c0cc000000cc00c3300031
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0f00c3cf30fcffcf3cf3ccfccf00f0fccc03330cccf30330c0383c0e3c0cf30f3
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 11285445387
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8c0e3cc803230c8cf200c4ccc3f3000c00000c00330331
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3c30fffcfc0ffc3cf33fccfc3300ccc330ccfcf3
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
