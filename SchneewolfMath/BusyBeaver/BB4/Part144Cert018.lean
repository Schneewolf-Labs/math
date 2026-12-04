import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c1551M : Machine 4 := unpackMachine4 24259188457
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffcff30ffc3f3cfc8ff2cfcf0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 24387188457
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fdc0c40f1c3c70cc0f30c0c00c0c3003333cc
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc3c3cf0cfc30fcb3f20ff40f2c3c8ff2
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 24451188457
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3c40fdc3f703100c0c3030300f1
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcfc30ffc3c30fcb3f23fcb3c3
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 24579188457
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40fdc3f703100c0c3030300f1
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc33fc83c3cf0c0ff
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 24707188457
noncomputable def c1555tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a2f1aaf1300ebc6abc4c0000b9b1c50a8b8e2bc4c03ae38af130002800040c000ab9990300002e6618000000000600a8280001800000b9b0600002ae6c40c
noncomputable def c1555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d7c0071aad45f038d6ab40544573b99015155cee6517c0071aad0001330ca040004d8328103af5aaf13005400002810000000ca040540003895
noncomputable def c1555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724732394572) c1555tll c1555tlr
noncomputable def c1555trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa8b8e355e203ae38d57880545573bb1001d55ceec400280715a275f15ad6ab40544573bb145f11ad6ab5d7c46b5aad45f15ad6ab40074573bb1
noncomputable def c1555trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5456ab9df001d5aae77c000557363b01511aae77c00746ab9df000115ccc0c0000e2b99703af1ad5788a8bd6b55e203af5ad5788002d573623
noncomputable def c1555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724715656674) c1555trl c1555trr
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2026165721773) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x56b58d6a38d6ab9c57300e2b9b2b55c6ab1c56b9980018000), (unpackWindows 6 3 5 0xeb9517001c02a00028000), c1555t⟩
theorem c1555tll_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tll.values = true := by
  decide +kernel
theorem c1555tlr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tlr.values = true := by
  decide +kernel
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724732394572) c1555tll c1555tlr (by decide +kernel) c1555tll_closed c1555tlr_closed
theorem c1555trl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trl.values = true := by
  decide +kernel
theorem c1555trr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555trr.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724715656674) c1555trl c1555trr (by decide +kernel) c1555trl_closed c1555trr_closed
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2026165721773) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 24771188457
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c0fff0cfc8c0fd03ff40ff203cc4300c300c433f0000c330300ffc000f1
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 24835188457
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c0fff03cc833f20330c00f1303f4300c000c33030300c40332
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 24899188457
noncomputable def c1558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb0fd0ff73fdc0f733d03c70f1cfc40fd
noncomputable def c1558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1558tll c1558tlr
noncomputable def c1558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f3033c0c0c3c00cc03cfc8ff2000c303
noncomputable def c1558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33f0ffc03f0f0f3c33f0f03f
noncomputable def c1558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1558trl c1558trr
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1558t⟩
theorem c1558tll_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tll.values = true := by
  decide +kernel
theorem c1558tlr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tlr.values = true := by
  decide +kernel
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1558tll c1558tlr (by decide +kernel) c1558tll_closed c1558tlr_closed
theorem c1558trl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558trl.values = true := by
  decide +kernel
theorem c1558trr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558trr.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1558trl c1558trr (by decide +kernel) c1558trl_closed c1558trr_closed
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 25027188457
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f73fdc0f40f1c3c40fdff33ccc3f30c0c00c0c303333031
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3fcfff3cfffff20fcf3f2f3c83f23fcb3f3
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 25219188457
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80fdc3f43f2c0c40f100c0c3030330f1
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff0fcf3f33fcfcff
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 25347188457
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffc3ff203fcccffd303f4c3fd0cfc800f10ff30c0310c0300030cc0c00ff00cf300ff1
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 25411188457
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0ffc80ff333ff4c0fd30ff433f2003c43fcc300c4300c000c330300cf300ff1
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 25475188457
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc33f203fc80ff3300c400f1000c330300c030c0fd
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 25539188457
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffcff30ffc3f3cfc8ff2cfcf0fdc3c40fdc0c403030c0c0c03c43f2
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
