import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c1410M : Machine 4 := unpackMachine4 4866317247
noncomputable def c1410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfccff303cc3333ccccf33cc003330c000000c033030cc
noncomputable def c1410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc340cd0c3730d3c37f310037331c0c43313cc700d
noncomputable def c1410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1410tll c1410tlr
noncomputable def c1410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc3333cbcf200cf3323cc8c3200cb0320ccb0f2
noncomputable def c1410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc03cc0ff03ccf3f3ccf330ccf333fccc00f
noncomputable def c1410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1410trl c1410trr
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1410t⟩
theorem c1410tll_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tll.values = true := by
  decide +kernel
theorem c1410tlr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tlr.values = true := by
  decide +kernel
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1410tll c1410tlr (by decide +kernel) c1410tll_closed c1410tlr_closed
theorem c1410trl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trl.values = true := by
  decide +kernel
theorem c1410trr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410trr.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1410trl c1410trr (by decide +kernel) c1410trl_closed c1410trr_closed
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 8706317247
noncomputable def c1411tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c033300cf30000c30300c0c300c000003000f000cc0
noncomputable def c1411tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f31f0c4331ccc4031c0c4fcc3333cccff30c31
noncomputable def c1411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1411tll c1411tlr
noncomputable def c1411trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233cbc32c334c323ccb30d3c37c0dc034c0d0c37f0d
noncomputable def c1411trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f003f00f303cf33fcccc3300cf033f0cfcf3
noncomputable def c1411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1411trl c1411trr
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1411t⟩
theorem c1411tll_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tll.values = true := by
  decide +kernel
theorem c1411tlr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tlr.values = true := by
  decide +kernel
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1411tll c1411tlr (by decide +kernel) c1411tll_closed c1411tlr_closed
theorem c1411trl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411trl.values = true := by
  decide +kernel
theorem c1411trr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411trr.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1411trl c1411trr (by decide +kernel) c1411trl_closed c1411trr_closed
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 15106317247
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37ccc00c433103000cc0000c00f000ccc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3300fcc3f33c80333037c0d30c8c33
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 16386317247
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c4ccc00000c00333ccc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc33f0cccf2c034c32f0c8033
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 17666317247
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc33f0cccf230cbc3200cc00d00c4331333000003000ccf33300d
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 2306373247
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc0ff3000cc0f33003cc00c300f0c000003c000f0303f0c0
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc400313c0c7f0310f330fccc3c333f0cc03333fccc
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8333d3ccf7f33d00cf4c33dfccc4c03df00f7c33d
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3cf00ffc03cf30fff3c8f0330c3cbf0f20f3cbf033
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 4866373247
noncomputable def c1416tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cc30333c0cc3f3003cc0cf303fcc03330330c003303c0c000000c0c00c303ccc0
noncomputable def c1416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc7003dcccc403310ccc4f331ff3333ccc3f333cccc03330cccc0f3300031
noncomputable def c1416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209100) c1416tll c1416tlr
noncomputable def c1416trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c830f20c0c8c032f00c8c0f23ccf4333dcccf4c33d00cf7033df0cf7f33d
noncomputable def c1416trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30ffc03f300f3c03f330fcc0ccfcf2ff3cbccf2fc3c8ccf20f3c8f033
noncomputable def c1416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1416trl c1416trr
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1416t⟩
theorem c1416tll_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tll.values = true := by
  decide +kernel
theorem c1416tlr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tlr.values = true := by
  decide +kernel
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209100) c1416tll c1416tlr (by decide +kernel) c1416tll_closed c1416tlr_closed
theorem c1416trl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trl.values = true := by
  decide +kernel
theorem c1416trr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416trr.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1416trl c1416trr (by decide +kernel) c1416trl_closed c1416trr_closed
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 8706373247
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc4c0310c3303c0ccf03330cc0c0303cc0cf30330c00000030c003303300c
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f3cc3f3cf2cc3c83cf23c0cc3032cc0c8033d30cc4c03d30cf430f2
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 15106373247
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3100cc7fcc00c3303cccfc3000cc000003f0000c3003cc0
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccfc3cf23c0ccf03f3ccf430323c0f4033d30cf430f2
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 17666373247
noncomputable def c1419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc0f300fcc0ff303f0c00000030c03c3000cc0
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f4003100cc4fcccfc3300ccc0f333fccc
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1419tll c1419tlr
noncomputable def c1419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2fccf43032fc0c8333d00cf4c33df0cf4f33d
noncomputable def c1419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfff03f3ccfff0330f3cbfcf23c0ccf03f
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1419t⟩
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  decide +kernel
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 1061581247
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f7ff1c0f73f1f3c43f13fc7031ff300313330000f003c0cf330cf1
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe33f8c32f0fbcfe3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 12546389247
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3333c8033003c331c0f4ccc00000c000c4c32
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 25346389247
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cb03d30c803100003c03330331
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 3586397247
noncomputable def c1423tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc40fcc0ff3003cc000000fc00c33033cc
noncomputable def c1423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff403fd30ff4c0fd300f7c03d003f7c0fd
noncomputable def c1423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1423tll c1423tlr
noncomputable def c1423trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3ccf0330c3cc33f233ff7cffd0c0c83ff2
noncomputable def c1423trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf0cf3cf3c3ff30cfccf3f303fccfff3
noncomputable def c1423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1423trl c1423trr
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1423t⟩
theorem c1423tll_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tll.values = true := by
  decide +kernel
theorem c1423tlr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlr.values = true := by
  decide +kernel
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1423tll c1423tlr (by decide +kernel) c1423tll_closed c1423tlr_closed
theorem c1423trl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trl.values = true := by
  decide +kernel
theorem c1423trr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trr.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1423trl c1423trr (by decide +kernel) c1423trl_closed c1423trr_closed
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 15106397247
noncomputable def c1424tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a6e08d5d50002c6ab9242a6e0055d5000056ab6140000000040000056ab10000000aad8500028007924
noncomputable def c1424tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a04054c62bc5c015358af170a9bd6b57542a6f58d5d50a9b82b57542a6f1ad5d50054822bc5c
noncomputable def c1424tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729010100052) c1424tlll c1424tllr
noncomputable def c1424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4ddc000235400646b5aad00195ad6ab40595635aad016408d6ab40594635aad00180ad6ab4a9c56b1aad2a700ac6ab4a9c46b1aad2a7118c6ab40590000a9d2a700046ab4a9c0231aad2a7158c6ab40060015aad
noncomputable def c1424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89531009) c1424tll c1424tlr
noncomputable def c1424trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1520000e0c002800048a000b5aad22937746b58d54ddd58d635537702b58d54ddd5ad635537702358d54ddd5ac635537700158d54ddc0ac635537702318d54ddd18c635537756318d54ddd1ac635537746358d5
noncomputable def c1424trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15358d578c05482355e3015318d578c00280155cb2a6f1ac56eca9bd6b15bb000b1ad572ca9bd6315bb2a6e08c56eca9bc6315bb00015ad56cc054c6b5baf01535ad6ebc00002b55b32a6e00456eca9b82b15bb
noncomputable def c1424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22685637551) c1424trl c1424trr
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337613949141) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xad6b1ad415ad6358c6a08d400ad6b18d620ac6b18c63104620046b558000), (unpackWindows 4 3 5 0x2a6e02a40028000), c1424t⟩
theorem c1424tlll_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tlll.values = true := by
  decide +kernel
theorem c1424tllr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tllr.values = true := by
  decide +kernel
theorem c1424tll_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729010100052) c1424tlll c1424tllr (by decide +kernel) c1424tlll_closed c1424tllr_closed
theorem c1424tlr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tlr.values = true := by
  decide +kernel
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89531009) c1424tll c1424tlr (by decide +kernel) c1424tll_closed c1424tlr_closed
theorem c1424trl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424trl.values = true := by
  decide +kernel
theorem c1424trr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424trr.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22685637551) c1424trl c1424trr (by decide +kernel) c1424trl_closed c1424trr_closed
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337613949141) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 16386397247
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff70fdf3f7c3d0cc703d03f40313f33fccf3300000f00ccc0f33c31
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f3fcfff333ffcf3f0cccf333cbffd30cbc323fc83f3
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 2319045267
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c310cc4031c0c4c31c300ccc00030000303ccc
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f00e00cfc33f0c8cf23cc7f3130cbcf2
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 3599045267
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4ccc00000c0c303ccc
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c033f0cfcf2fcc4c3233cb00e
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 4879045267
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc7ccc00c703103330cc00000c0c300ccc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03f00e00ccc3333cbcf2fcc703230c800e
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 8719045267
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313333ccc00c7c0c03330c000000c030330cc
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0fc03803330cccf2f3cb0323cc7f3130c800e
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 12559045267
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f200cc433310c0c830cc0000000c0303000031
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c300f3c03cf033300380033c00cc000f
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 16399045267
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc7031f0c43313333ccc00000c0c300031
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc038033f0cccf2fcc4c32f0cbcf2
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 17679045267
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4ccc00000c0c303ccc
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc038033f0cccf2fcc4c32f0cbcf2
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 18959045267
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4ccc00000c0c303ccc
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc033f0cfcf2fcc4c3233cb00e
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 21519045267
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4ccc00000c0c303ccc
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc033f0cfcf2fcc4c3233cb00e
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 24079045267
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313333ccc00000c0c300031
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc033f0cf03fc038cce30c8cf2f3cbcce
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 25359045267
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f20ffc80f310c0c8f0f20c330003100000c0c003f003331
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3ffffc0fcf0ffc00ccf03303fcc33ff
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 1045581267
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333038c33003803230cb00e03c4ccc00c400c0000c00033003d
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 2335045267
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31f33003130c40cc00030000300ccc
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00ccc33f0cc00e30cbc3233cb00e
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 11295045267
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833100c8ccc00000c00330031
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33003c033003b00e3038c33
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 12575045267
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc33c038033f0cccf20cc4c32333000003000cc00c400e
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 16415045267
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c4ccc00000c00333ccc
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc33f0cf00ef0c8cf20038033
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
noncomputable def c1442M : Machine 4 := unpackMachine4 17695045267
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc33f0cf00e33c800e00ccc3200c4331333000003000ccf333c32
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 18975045267
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f30cfc33c038cf200380330cc7ccc00c40cc00000c03330c32
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 21535045267
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f00cc00ec038c3330c80310cc40cc00000c03330cf2
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 24095045267
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330ec03830e33c8f3203c800e0cc4fcc00c40cc00000c03330c32
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcf330fc33f3ccfc330ccc033c338cce30cff33
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 25375045267
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2003833130c8cf20330ccc00000c00f00031
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f00ccc33f0cccff
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 1061581267
noncomputable def c1447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff330cc3333ccc3033c0c0000c00f0000cc
noncomputable def c1447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff133c7cf1c0c40f1c3c43f1
noncomputable def c1447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1447tll c1447tlr
noncomputable def c1447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cb3fd3ff7ffd33f7cfdf0f40fdc3f43fd
noncomputable def c1447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cf3fe3ffbffec3f8cfec0f8c3ef0fbcfe
noncomputable def c1447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1447trl c1447trr
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tll_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tll.values = true := by
  decide +kernel
theorem c1447tlr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tlr.values = true := by
  decide +kernel
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1447tll c1447tlr (by decide +kernel) c1447tll_closed c1447tlr_closed
theorem c1447trl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447trl.values = true := by
  decide +kernel
theorem c1447trr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447trr.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1447trl c1447trr (by decide +kernel) c1447trl_closed c1447trr_closed
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 1077493267
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310c34ccc0000cc03f00fcc
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cf3fec0fb33ec3fbc33
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 1077501267
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310c34ccc0000cc03f00fcc
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cf3fec0fb33ec3fbc33
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 1077533267
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc32c0f80310000cc0333033d
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 1077541267
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc32c0fbc3e00c4cf10000cc0333033d
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 1080701267
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc830d3334fcd00c4cf10000ccc3f30ff1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffcfffef0cff33c3fbcfef0fb33efcfb3fe
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 12603845267
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc33c0f8033003c33130c8ccc00000c000c4cf2
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 25403845267
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c03330331
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 4927045267
noncomputable def c1455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc40fcc0ff3003cc000000fc00c33033cc
noncomputable def c1455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f800fe303f8c03e0c0c833f20ffcbc03e
noncomputable def c1455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1455tll c1455tlr
noncomputable def c1455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3ccf0330c3cccffe30ffbc3fe03ffbcffe
noncomputable def c1455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf0cf3cf3c3ff30cfccf3f303fccfff3
noncomputable def c1455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1455trl c1455trr
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1455t⟩
theorem c1455tll_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tll.values = true := by
  decide +kernel
theorem c1455tlr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tlr.values = true := by
  decide +kernel
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1455tll c1455tlr (by decide +kernel) c1455tll_closed c1455tlr_closed
theorem c1455trl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455trl.values = true := by
  decide +kernel
theorem c1455trr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455trr.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1455trl c1455trr (by decide +kernel) c1455trl_closed c1455trr_closed
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 8767045267
noncomputable def c1456tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x252682f8924000b7be2490b2682f89246b5a0be24924d682f89246c9a0be249000282f8924015a0be249000002ef814000000004000005eef100000a001e490ad682f8924
noncomputable def c1456tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b2902ef54894a40bbd5224d902ef5482b640bbd521ad902ef5482ca40bbd521b26def8924949b7be24924d6def89242b5b7be2491ad6def89242c9b7be249005902ef548
noncomputable def c1456tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23319251236) c1456tlll c1456tllr
noncomputable def c1456tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad902f496c93640bd25b005902f496c6ca400525b2529001496c2b640bd25b1ad9001496c936400525b0059001496c6ca4001e5b2529000796c2b6400525b0b29001496c
noncomputable def c1456tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad95dea6c9936577a9b240595dea6c96c9b77a9b26526ddea6c92b6577a9b25ad6ddea6c9935b77a9b24056ddea6c900017788a04002ddea6c92b5b77a9b24b26ddea6c9
noncomputable def c1456tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1456tlrl c1456tlrr
noncomputable def c1456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 766920128876) c1456tll c1456tlr
noncomputable def c1456trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb2682ef4aa6c9a0bbd2a9ad682ef4aa015a0bbd2a8ad682ef4aa935a0bbd2a8002deef48a01640002e78002800048a6ca577a9b265295dea6c9000a0bbd22a5290000b9e
noncomputable def c1456trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb290017dd26ca4005f749b290000dd20020005eef8b290000dd294a40003748b26deef4aa6c9b7bbd2a9ad6deef4aa015b7bbd2a8ad6deef4aa935b7bbd2aa526deef4aa
noncomputable def c1456trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2552958481578) c1456trll c1456trlr
noncomputable def c1456trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad48017c3f9352005f0fc0548017c3f01520000e0e52d80003832b52005f0fcad902f7de26b640bdf78a4d90017de22b64005f789ad90017de201640bdf78a4d902f7de2
noncomputable def c1456trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb2d8017a5f6cb6005e97db2d8000a5f94a4005df2cb2d8000a5f94b6000297c00280177cb2ca4005df2e4d482f7c3f2b520bdf0fdad482f7c3f00000bddf0db2900177cb
noncomputable def c1456trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22685908031) c1456trrl c1456trrr
noncomputable def c1456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23890853346) c1456trl c1456trr
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767018575561) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2f7002f7bbc1778000), (unpackWindows 16 3 5 0x94a4d948b2949b26b6456c80594a4d6c9a59364d6b5ad2b5a02b40028000), c1456t⟩
theorem c1456tlll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlll.values = true := by
  decide +kernel
theorem c1456tllr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tllr.values = true := by
  decide +kernel
theorem c1456tll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23319251236) c1456tlll c1456tllr (by decide +kernel) c1456tlll_closed c1456tllr_closed
theorem c1456tlrl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlrl.values = true := by
  decide +kernel
theorem c1456tlrr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlrr.values = true := by
  decide +kernel
theorem c1456tlr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1456tlrl c1456tlrr (by decide +kernel) c1456tlrl_closed c1456tlrr_closed
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 766920128876) c1456tll c1456tlr (by decide +kernel) c1456tll_closed c1456tlr_closed
theorem c1456trll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trll.values = true := by
  decide +kernel
theorem c1456trlr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trlr.values = true := by
  decide +kernel
theorem c1456trl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2552958481578) c1456trll c1456trlr (by decide +kernel) c1456trll_closed c1456trlr_closed
theorem c1456trrl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trrl.values = true := by
  decide +kernel
theorem c1456trrr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trrr.values = true := by
  decide +kernel
theorem c1456trr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22685908031) c1456trrl c1456trrr (by decide +kernel) c1456trrl_closed c1456trrr_closed
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23890853346) c1456trl c1456trr (by decide +kernel) c1456trl_closed c1456trr_closed
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767018575561) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 11327045267
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3eccf8ff23cc8cf2c0f8c3200c43310f300000f00ccc3f30332
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf033fccff03cff3ffcff0ff3cff3333cf3fec3f83fef0cc3f3
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 12607045267
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fb33e03f8ff23cc8cf2c0f83313f30031333000003003c00f30c32
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fc0f003cc0f3c3cff3f3cc3f3fccf3fe00cfc3333cfff3
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 15167045267
noncomputable def c1459tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a6e09d6150002ceab7242a6e005615000056ab6140000000040000056ab10000000aad8500028007724
noncomputable def c1459tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a04054ce6bc5c015359af170a9bd6b58542a6f59d6150a9b82b58542a6f3ad6150054826bc5c
noncomputable def c1459tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729018751060) c1459tlll c1459tllr
noncomputable def c1459tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x193ad6ab80575675aae00180ad6ab80570275aae2a715aceab80060015aae015d39d6ab8a9c02b3aae2a7139ceab8a9c5673aae2a70004eab8002800048a000b5aad2280570000a9e2a7009ceab8a9c4eb3aae
noncomputable def c1459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89531009) c1459tll c1459tlr
noncomputable def c1459trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1520000e0d3784eb59d64de15ad675937856759d64de009d67593784e759d64de00ad675937856b39d64de00ace7593784eb39d64de139ce75937800009d64de0004e75937802739d64de159ce75937800159d6
noncomputable def c1459trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15359d578c05482755e3015339d578ca9bceb35c32a6f59cd70ca9b82b35c32a6f5acd70ca9b82735c3000b3ad56eca9b80135c300015ad56cc054ceb5baf01535ad6ebc00002b55b3000a00556eca9bce735c3
noncomputable def c1459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22685637551) c1459trl c1459trr
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1701534382) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xad6b3ad415ad6759cea09d400ad6b39d660aceb39ce7304e6004eb558000), (unpackWindows 4 3 5 0x2a6e02a40028000), c1459t⟩
theorem c1459tlll_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tlll.values = true := by
  decide +kernel
theorem c1459tllr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tllr.values = true := by
  decide +kernel
theorem c1459tll_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729018751060) c1459tlll c1459tllr (by decide +kernel) c1459tlll_closed c1459tllr_closed
theorem c1459tlr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tlr.values = true := by
  decide +kernel
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89531009) c1459tll c1459tlr (by decide +kernel) c1459tll_closed c1459tlr_closed
theorem c1459trl_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trl.values = true := by
  decide +kernel
theorem c1459trr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459trr.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22685637551) c1459trl c1459trr (by decide +kernel) c1459trl_closed c1459trr_closed
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1701534382) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 17727045267
noncomputable def c1460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fb03ef0f8cf230cbc323fc80313f33fccf3300000f00ccc0f30331
noncomputable def c1460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fcff3ffcccfff3cfc3333cf3fef3f83fefff83f3
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1460t⟩
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  decide +kernel
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 19007045267
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2c0f8c3200c433133c83cc3f30ccc00003c0f333fcc
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3fcfff3f0fccf3f3cf3fec3f83fef0cc3f3
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 21567045267
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2c0f833130c8cf20f30fcc00003c03330031
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcff3f0ffcfff0cccf3c3f83fecff83f3
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 24127045267
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f80fe33c83f23fc80310cc4ccc00003c00f30c32
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33cc3f30ff8ffef0cfc3f
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 25407045267
noncomputable def c1464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f8c3233c8ff20f3003100003c03330331
noncomputable def c1464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f0ffbc3333cccff
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tl.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464tr.values = true := by
  decide +kernel
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 8706309287
noncomputable def c1465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f30c8c33f0cc03100340cc0000c003330032
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1465t⟩
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  decide +kernel
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 8706389287
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320cf4c320cc4fcc00c403d3030cc00030f000000c000300ccc
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3c3ff0ff03f00f303f30ffccc333cccf03333c8033f0cfcf3
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 12546245287
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0ff0cc03330cc00f30c80310cc40cc00000c03330cf2
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 15106309287
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc3300fcc3200cb03230cc00d00c7031c33000030000cc333300d
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 21506309287
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff23cc8cf200c83310c34c323f300cc3330cc000000c03f00031
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3ff3fffcfc33fccff0ffc0ffff300fff33f0ccf33f3cfc3f
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 21506389287
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff203c8cf230c83310cf4f323f300cc3330cc000000c03f00031
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3ff3fffcff33f3cff0fff0ff03f30ffff3fccfcf300fc33f
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 24069445287
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc4031c0c4331c030ccc00000c0c303ccc
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc033f0cf03ff3c8ccefcc4c3233cbcce
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 24085445287
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc4c3233c8ccc00003c00c30031
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f33f3bc3303cf03f
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 24095045287
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333338fce3fc80f233c80ce30c80310cc4ccc00000c03f30f32
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffffffc3fcf3ffcffcff0cfcc3ff0ffff3fccfcf3c0ff33f
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 24117445287
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff233f8c3233c83f20f3003100003c03330331
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ffbc33c0fccff
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 24127045287
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf20fc8ff200c433100003c03330c32
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfffc0ffc3f3ffbc330fcccff
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 25346245287
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3233c8ff20f3003100003c03330331
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fcf03ff0fccff
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 1026245327
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf32f0cff333f30031000030c3330c32
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 3586253347
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313333ccc00000c0c300031
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0cff0d0c3730d3c34c32
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 4866253347
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc70cc33330c000000c00333ccc
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03ccf2f3c8c33fc370320c3730d3c34c32
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 16386253347
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c7c310cc4ccc00000c0c303ccc
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cbcf2f0ccc320c34f0dfc37c32
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 17666253347
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c43313cc4ccc00000c0c303ccc
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf2f0cfc323c37f0d30c8cf2
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 1029461347
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0c4c31f0c7ccc00030003330031
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc32303bf0d0c3730d3c34c32
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 1032661347
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf30d30c8c0ec0c40f10000ccc00c430d
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 1039061347
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc32303b03300c40f10000cc0333030d
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 1045461347
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c34c323038031000000c33300f1
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 1048661347
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c34c3230380f10000ccc00c400d
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 1061461347
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc330c3730d30cb03103c4ccc0003c0000c4c0d
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 1064661347
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3230fbf0dcc34f0d30cb0f1f0c40f100c40003333cccc0c430d
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 1067861347
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3efc3730d3c34c32c3c703103c7ccc0000ccc00c430d
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 1071061347
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3230f80f10000ccc00c430d
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 1080661347
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0cd30c8c3e03c400d0000ccc00c430d
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 3586269347
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3203cbc33c0c430d0000ccc00c730d
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 4866269347
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc430d0cc73313cc7ccc00c70cc00000cc3333031
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3c8c33f0cc0f2c3cb0323c37f0d30c8cf2
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 16386269347
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0f2f0cfc32fc34c3203cb30df0c430d00c40003333cccc0c4f0d
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 17666269347
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3cbc33f0cbf0d30c80f2cc370310c37ccc0000ccc00c4f0d
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 3586277347
noncomputable def c1496tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7fc03333ccc0f033c000000c0c300fc0
noncomputable def c1496tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3430dcc34f0dfcc400d0cc73313cc700d
noncomputable def c1496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1496tll c1496tlr
noncomputable def c1496trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccff2ffc803330c8cf2c3343cdcf37cf2
noncomputable def c1496trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033fccf0f3c00fc3cc3f3cfcfc0f
noncomputable def c1496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1496trl c1496trr
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1496t⟩
theorem c1496tll_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tll.values = true := by
  decide +kernel
theorem c1496tlr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tlr.values = true := by
  decide +kernel
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1496tll c1496tlr (by decide +kernel) c1496tll_closed c1496tlr_closed
theorem c1496trl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496trl.values = true := by
  decide +kernel
theorem c1496trr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496trr.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1496trl c1496trr (by decide +kernel) c1496trl_closed c1496trr_closed
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 16386277347
noncomputable def c1497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c7fc03333ccc0f033c00000cc0f300fc0
noncomputable def c1497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37c0d0c3730d3cc7f31f0c4331ccc4c0d
noncomputable def c1497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1497tll c1497tlr
noncomputable def c1497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2c0cccf2f3c8ff2ff34c323337ccd3f37c32
noncomputable def c1497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffff0fff3ff3ffcfcf03f03cf0f30fcfc3f
noncomputable def c1497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1497trl c1497trr
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1497t⟩
theorem c1497tll_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tll.values = true := by
  decide +kernel
theorem c1497tlr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tlr.values = true := by
  decide +kernel
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1497tll c1497tlr (by decide +kernel) c1497tll_closed c1497tlr_closed
theorem c1497trl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497trl.values = true := by
  decide +kernel
theorem c1497trr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497trr.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1497trl c1497trr (by decide +kernel) c1497trl_closed c1497trr_closed
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 1026293347
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf32f0cff3300c430d0000ccc3f30c32
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 1026301347
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf32f0cff3300c430d0000ccc3f30c32
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 4866309347
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b768132bd1a3680000e080568132bd1000128c8a0400001327156d1a04caf44000265191c000a00264b28da000991c00000000400ada000991cbb6800264700000002281
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x381328bb015a04ca91db468000a276d0e000120c05580004836dda000289e8db80096cabb6e0025b28ada00096ca00009938e08002800058a2b6e0025b28002a6516ca
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3219614860162) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26499440048000), (unpackWindows 11 3 5 0x176de8db95b7bb6946d0ada36ed6d1a02b40028000), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3219614860162) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 8706309347
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c320cc400d0c34ccc3f30f0c0000c0c0330031
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3cf33fcccc3333c8ff2f0cfcf3
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 12546309347
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c320c340323cc8fcc00c40cc00000c03330331
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3fcf3ffccf3330cfc33fccc00f
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 21506309347
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c830d00c8c323f3003100000cc3330331
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcfffccfcf330cfc333ccfff3
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 25346309347
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c320c340323cc8fcc00c40cc00003c03330331
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfffcfccff0ffc3f3ffcff33f0ccf33f3cfc3f
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 3586317347
noncomputable def c1505tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22815d23275e4d1b48c9d79348b680000a04002800992c0000000040000049c91006d0a0026470002c9d792c
noncomputable def c1505tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22da3af27452ae8ebca2e62da3af28b92ae8ebc9d14aba01328b9000004c9c562da01327150000ebc9c562da01328b9
noncomputable def c1505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59908737) c1505tll c1505tlr
noncomputable def c1505trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x264e4836d23275db2a85380004830156000120db4880096ca000a0001628002c9c958a5d220025b29748c9d76ca
noncomputable def c1505trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa45b793a97e916de4ebd3a45a993a97e916a64ebd3a45a000289c055a64ea270157793a89c055de4ebd3
noncomputable def c1505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98886787) c1505trl c1505trr
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1873276830594) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x93aeebc80995e4e4c9d27240048000), (unpackWindows 9 3 5 0x45b42ae8da45748d22d0156da140028000), c1505t⟩
theorem c1505tll_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tll.values = true := by
  decide +kernel
theorem c1505tlr_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tlr.values = true := by
  decide +kernel
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59908737) c1505tll c1505tlr (by decide +kernel) c1505tll_closed c1505tlr_closed
theorem c1505trl_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505trl.values = true := by
  decide +kernel
theorem c1505trr_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505trr.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98886787) c1505trl c1505trr (by decide +kernel) c1505trl_closed c1505trr_closed
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1873276830594) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 16386317347
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8b6e04ca2e5b528000382000004c9c562da81327152aea04ca2e62da800028100000008a05b52800991c0000000040000049c9100000a00264b00003922281
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b16a64ebd7bc5a993af5eb168000aa7bc5a0002a9c055a64eaa7a94e000120c0558000483000b272562975880096ca6de20025b28000264e483
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1324c9d27240048000), (unpackWindows 11 3 5 0x116de2da95756de2bac6f16d62d0156da940028000), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 17666317347
noncomputable def c1507tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5aad6b9442a6eb5ae51005a9d6b9442a6e75ae510007ad6b944000a001e490a9b80eb94400000000400000498710000012c1c4000079d6b944
noncomputable def c1507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cb0748a2a6e03ca2c8054ad72c5d000a0001228002c98748a0000b5cb0f4002ad72c550000c388a0400060e2281000003c98540549d72c5d
noncomputable def c1507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1507tll c1507tlr
noncomputable def c1507trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x549e4cb9f0152b962e7c0001e4c3830000b960e0c0002e58797016ab5ca388a9bad728e2016a75ca388a9b9d728e2001eb5ca3880548000383
noncomputable def c1507trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4de2b5ad72d3789d6b5cb03e2b5ad72cb58ad6b5cb4de203ad72c0f89d6b5cb4de2001d72c0f880eb5cb2d6203ad72cb589d6b5cb
noncomputable def c1507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719686311) c1507trl c1507trr
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2044143842) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5cb0b5c8eb900f23c98b5aceb580eb960f261c0038000), (unpackWindows 6 3 5 0xa9b80b5001e02a40028000), c1507t⟩
theorem c1507tll_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tll.values = true := by
  decide +kernel
theorem c1507tlr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tlr.values = true := by
  decide +kernel
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1507tll c1507tlr (by decide +kernel) c1507tll_closed c1507tlr_closed
theorem c1507trl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507trl.values = true := by
  decide +kernel
theorem c1507trr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507trr.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719686311) c1507trl c1507trr (by decide +kernel) c1507trl_closed c1507trr_closed
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2044143842) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 1026333347
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330cf4c3233300003300031
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 1029541347
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc32f03bf3d0cf4f3d30c8cf130c7c31f330000c000ccc00c7cf1
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
