import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c1406M : Machine 4 := unpackMachine4 17845441367
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c043cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfbff2f0f833e03cbcf2f0c8332fcc83f2
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf330ff8ffe03f8cfef3fbffe
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 17845441387
noncomputable def c1407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32f0cbfcc0004301f3303cc00003c03330fcc
noncomputable def c1407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbff2f0fbf3ef3c83f2fcc80f233c8ff2
noncomputable def c1407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1407tll c1407tlr
noncomputable def c1407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc3333ccff33fff8c33f3f83fe3ffbc33
noncomputable def c1407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3fffccc3ff0fff3f
noncomputable def c1407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1407trl c1407trr
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tll_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tll.values = true := by
  decide +kernel
theorem c1407tlr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tlr.values = true := by
  decide +kernel
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1407tll c1407tlr (by decide +kernel) c1407tll_closed c1407tlr_closed
theorem c1407trl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407trl.values = true := by
  decide +kernel
theorem c1407trr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407trr.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1407trl c1407trr (by decide +kernel) c1407trl_closed c1407trr_closed
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 17845441467
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f2000430100c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc33f0ccc3ff3f8ffef0f80fe33fbffe
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 17845441487
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc80320004301f0c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cfcfe03f8cfefff8c3f
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 17845441527
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32f0cbffc0004301f3f03fc00003c033f0ffc
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc33f0ccc3f33fbcfe0fcbc3e03fbffe
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 17845441567
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c80f2000430100c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff30cfc3330fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 17845441587
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc80320004301f0c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff0fccc3f0fffffe30cfcfe03f8cfe3ffbc33
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 19125441227
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f0133c070001ccf30000103c07000c3033303c00000003c030f0033cc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fff0333c3f830333c0fcc3f2003f803f2cfc040032c0fcb00fe
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 19125441287
noncomputable def c1414tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ccc0f30c3cc0cf30c3c00000003c0c0f0003cc
noncomputable def c1414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcb3f01000c8cf01c00040f01c3c043f01
noncomputable def c1414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c1414tll c1414tlr
noncomputable def c1414trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0ccf0fe0c0cc30fe30fc800fec03fb30fe
noncomputable def c1414trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fcc0ff0c3fc00ff0c0ff303f3c0ff00ff
noncomputable def c1414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1414trl c1414trr
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1414t⟩
theorem c1414tll_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tll.values = true := by
  decide +kernel
theorem c1414tlr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tlr.values = true := by
  decide +kernel
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c1414tll c1414tlr (by decide +kernel) c1414tll_closed c1414tlr_closed
theorem c1414trl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trl.values = true := by
  decide +kernel
theorem c1414trr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414trr.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1414trl c1414trr (by decide +kernel) c1414trl_closed c1414trr_closed
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 19125441327
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3030c3c33f0c0030c0c00003000f03c0c
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c83f203f8032ff300010c04332
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc330ff8ffefffbc33
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 19125441367
noncomputable def c1416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x43cc3f33fcc0330ccc00000c00f03ccc
noncomputable def c1416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f83f200c833203c833e
noncomputable def c1416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1416tll c1416tlr
noncomputable def c1416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc330ff8ffefffbc33
noncomputable def c1416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c1416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1416trl c1416trr
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1416t⟩
theorem c1416tll_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tll.values = true := by
  decide +kernel
theorem c1416tlr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tlr.values = true := by
  decide +kernel
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1416tll c1416tlr (by decide +kernel) c1416tll_closed c1416tlr_closed
theorem c1416trl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416trl.values = true := by
  decide +kernel
theorem c1416trr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416trr.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1416trl c1416trr (by decide +kernel) c1416trl_closed c1416trr_closed
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 19125441387
noncomputable def c1417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80010c04fcc00003c00f33fcc
noncomputable def c1417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff8cfe03c83f203fbcfe
noncomputable def c1417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1417tll c1417tlr
noncomputable def c1417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff33f0cc3333ccccf3
noncomputable def c1417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c1417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1417trl c1417trr
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1417t⟩
theorem c1417tll_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tll.values = true := by
  decide +kernel
theorem c1417tlr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tlr.values = true := by
  decide +kernel
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1417tll c1417tlr (by decide +kernel) c1417tll_closed c1417tlr_closed
theorem c1417trl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417trl.values = true := by
  decide +kernel
theorem c1417trr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417trr.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1417trl c1417trr (by decide +kernel) c1417trl_closed c1417trr_closed
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 19125441467
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f203f830100c80f23ff3ffc00003c00ff0001
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc33f3f8ffefff8c3f
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 19125441487
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc830100c80f23ff3ffc00003c00ff0001
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f33fbcfe30cfc3f
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 19125441527
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc830100c80f23ff3ffc00003c00ff0001
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f33fbcfe30cfc3f
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 19125441567
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe00c80f20fcbffc00043fc00003c03ff0301
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc330ff8ffefff8c3f
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 19125441587
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f203f830100c80f23ff3ffc00003c00ff0001
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3ff3f8c33f0cfc3f
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 22965537207
noncomputable def c1423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c010c07fc000070010f033c00000cc0f300fc0
noncomputable def c1423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d3cf4c3df0f433df304fc13c07f013307fc1
noncomputable def c1423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1423tll c1423tlr
noncomputable def c1423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c8ffdfff4032f3f43fd03f70fd33f73fd
noncomputable def c1423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3330fccff03fb0fe0fcb3f2c0fb3fe
noncomputable def c1423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1423trl c1423trr
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1423t⟩
theorem c1423tll_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tll.values = true := by
  decide +kernel
theorem c1423tlr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tlr.values = true := by
  decide +kernel
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1423tll c1423tlr (by decide +kernel) c1423tll_closed c1423tlr_closed
theorem c1423trl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423trl.values = true := by
  decide +kernel
theorem c1423trr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423trr.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1423trl c1423trr (by decide +kernel) c1423trl_closed c1423trr_closed
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 2491841247
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc3fbff203f8c33cfc80320fc8001000300cc004ff2
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 2491841447
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333c0fe3fcbff2c3f83f200cb032c004000c0f000130073f2
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 3771849207
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc3fbff203f8c33cfc80320fcb0010000001c034ff2
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 3771889207
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f203f8c33003700d0000c000004032
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 3771929207
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333c0fe3fcbff2c3f83f2c0f4032c004000300000100f73f2
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 3771969207
noncomputable def c1429tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30001300043cc0cf3000001033030cc00000030c0cc300ccc0
noncomputable def c1429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33d000c8c03d00cf7033dccc04c0c1c0c04c3010cc04ccc1
noncomputable def c1429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c1429tll c1429tlr
noncomputable def c1429trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003ec0cf803f2c0fc8c3f2033cb0cf2003cb00f2303c8ccf2
noncomputable def c1429trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33c30cfcc33c3ccfcc03c330fc03f830330c03f330f
noncomputable def c1429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1429trl c1429trr
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1429t⟩
theorem c1429tll_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tll.values = true := by
  decide +kernel
theorem c1429tlr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tlr.values = true := by
  decide +kernel
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c1429tll c1429tlr (by decide +kernel) c1429tll_closed c1429tlr_closed
theorem c1429trl_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429trl.values = true := by
  decide +kernel
theorem c1429trr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429trr.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1429trl c1429trr (by decide +kernel) c1429trl_closed c1429trr_closed
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 15291841227
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323007c0100c80010003000f033001
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fc0fecfc8ff2ffcb0fe
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 15291841247
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc3fbff203f8c33cfc80320fc80010003c0cc004ff2
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 15291841267
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff03f8ff2ffcb0fe0fc8032c0c80010003c0cc0073f2
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 15291841327
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f203f8c33f030001000000c3030032
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 15291841367
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fe30cc0320003c0c00043f2
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 15291841447
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fc0fe3fcbff2c3f83f200cb032c004000f0f0001f0073f2
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 15291841467
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e00cbc320fcbffc0003c3cf3f0001
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30cfc3333fcffe33fbcfe0ffbffe
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 15291841487
noncomputable def c1437tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x373138201eadcb6792b3ab72d9e40000000880407a812d9e4000000004000fa8000ba4acea0002e92b3a812d9e4
noncomputable def c1437tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7812dcd6acea96e5b3807ae5b96ceaceb96e5b3800025b98be000004c5e4800065b989e000800262b807aa5b96ce
noncomputable def c1437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872330) c1437tll c1437tlr
noncomputable def c1437trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x275b8000483acea0025b7804580004837d6e000120e759b72dcd69d6604b7358003b72dcd63d66dcb73580fa80096de
noncomputable def c1437trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf96e6b1c0078009ac7000e96e6b1cf59e5b9ab79d660026adcf59a5b9ab79d6696e6ade759e5b9ab7
noncomputable def c1437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054817163959) c1437trl c1437trr
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054818360534) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x32dca5b96e5a04b40048000), (unpackWindows 9 3 5 0x567503ea03d67599eb3001e001c0020000), c1437t⟩
theorem c1437tll_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tll.values = true := by
  decide +kernel
theorem c1437tlr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tlr.values = true := by
  decide +kernel
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872330) c1437tll c1437tlr (by decide +kernel) c1437tll_closed c1437tlr_closed
theorem c1437trl_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437trl.values = true := by
  decide +kernel
theorem c1437trr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437trr.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054817163959) c1437trl c1437trr (by decide +kernel) c1437trl_closed c1437trr_closed
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054818360534) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 15291841527
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff033fc3cff00ffc0c3f0f0fc000000fc03c0f003fc
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff00fc80ff2000040f01000c800fe
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 15291841567
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff8cfe0ff8c330fc800100cbcfc0003c3cfff00fe
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 15291841587
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0fe30cc0320003c3c00043f2
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 16571849207
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f007c0d00cb00100030000004c01
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fc0fecfc8ff2ffcb0fe
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 16571929207
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3f203f8c3330f7c3d0003c000004032
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 3775089207
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb30dc3373cd000400d0000c003c0300d
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3f33fccccf30ccf330fc80fe0ff8cf3
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 8895041447
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe00c83f2c0f8cc1000033c0004fc1
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333ccf30ffb3fe30cc3f3
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 8895041467
noncomputable def c1445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cf3f3c0007c3c000030030f033c
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3fcbff203fbcf20ccbf3233c83f2
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1445tll c1445tlr
noncomputable def c1445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc330ff8ffefffbc33
noncomputable def c1445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f3fcfff3f03cccf
noncomputable def c1445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1445trl c1445trr
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tll.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tlr.values = true := by
  decide +kernel
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445trl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trl.values = true := by
  decide +kernel
theorem c1445trr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trr.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1445trl c1445trr (by decide +kernel) c1445trl_closed c1445trr_closed
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 15295041227
noncomputable def c1446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c000300000300cc
noncomputable def c1446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f004032c0cb0013f33fcc0004c01
noncomputable def c1446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1446tll c1446tlr
noncomputable def c1446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8ffefffb0fe3fcbff203f83fe
noncomputable def c1446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffcfccff3ffcfcff
noncomputable def c1446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1446trl c1446trr
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1446t⟩
theorem c1446tll_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tll.values = true := by
  decide +kernel
theorem c1446tlr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tlr.values = true := by
  decide +kernel
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1446tll c1446tlr (by decide +kernel) c1446tll_closed c1446tlr_closed
theorem c1446trl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trl.values = true := by
  decide +kernel
theorem c1446trr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trr.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1446trl c1446trr (by decide +kernel) c1446trl_closed c1446trr_closed
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 15295041267
noncomputable def c1447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc007fcc0007ccc0003c0c3330fcc
noncomputable def c1447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fb03e03f8ff2c0c83f2cfcbff2
noncomputable def c1447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1447tll c1447tlr
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffffcccff0fff3f3f3cc3f330cf3fe3ffbffe33ccff3
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tll_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tll.values = true := by
  decide +kernel
theorem c1447tlr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tlr.values = true := by
  decide +kernel
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1447tll c1447tlr (by decide +kernel) c1447tll_closed c1447tlr_closed
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 15295041327
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbcccff30001f030f0c000000c3033f0c
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f33fcccff30ccf330fc80fe0ff8cf3
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 15295041367
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc803e00040320ccbf0cf333c0c0000c0c3c33fcc
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fccff303fcf3303cc3fe3cf80fe30cccf3
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 15295041467
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2f0f800100cbc32f3f0ffc0003c3c33f3ffc
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30cfc3333fbcfefff83f3
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 15295041527
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc3fff033fc3cff00ffc0c3f0f0fc000000fc03c0f003fc
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03f30c3fc33ff03fc800fe03c04003200fc83033
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 15295041567
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fff000100cbcfc0003c3c33f0ffc
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3333f83fe3ff83f3
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 15295041587
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f8c330fcc00100cbcfc0003c3cfff03f2
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 2498385427
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4c01f00403d00f000100030003003001
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ff03c0cf33cbcf2c0c80f2c3c8c33
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 2498241527
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301000700130070c00003000030003c
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30ccc0f033c0f23c04032c0cb0f2
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 2549441547
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c070013004301c30003c00030000300001
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33303c0cf03cb0f2c304032c0c803e
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 3778369207
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cc0f033f0f200c80f230ccf010c07301000400003030c0c00403d
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 5093569207
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf7003d0cc07030130c073301c0004c0c00000400c0000003000c03000301
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300cf3033f300fcc0cc300f0033c003ec00fb00f2300c800f2303c83033
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 5093585207
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c0f4032c0cb0010000c00000403d
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fc0f033cc3333cbcf200f8c0f
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 5109441207
noncomputable def c1460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100000c0c303001
noncomputable def c1460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033c03ec0c80f2c3c8c33
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1460t⟩
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  decide +kernel
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 8898241207
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3333ccff300c833200003000004c33
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 10178257207
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03c8c33303c00d00000010c04032
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 10178337207
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf73013c04c010000001c004301
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f0f200cb03203c8c33
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 10181577207
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0f20038c33030403d00000010c04032
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 10213577207
noncomputable def c1465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303c0cf03c803e30cc0c100f40010000c000c04032
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1465t⟩
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  decide +kernel
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 15298257287
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370010034ccc0000c003030001
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fc0ccc3333cc0ff
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 15298305287
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c800dc0370320004cccf330c0c0000c00f033001
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff03f03fccf330cfc33f3cf0ff
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 15298337287
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc004c0100f4ccc0000c003030001
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffccf3c0cb03330cf03f
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 15298241527
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff00ffc3c3f003fc0cff0f03c003f00fc00000003c00c0f030fc
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3033003fc30ff000c803f23fff0000103c040ff2
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 15298289547
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ffc0004f3c000030030f0cfc
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcf3300c833230cccf3
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 15317441567
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ffc0004f3c000030030f0cfc
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcf3303383ce30cccf3
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 15349441567
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x103c04f3fc03ff0fffc3c0f0f0fc0000003c00c0f003fc
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3033003fc30ff0c3f833fe00fc80ff2003f83ffe
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 15355841567
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe33f83fe30cc3f20004032f3f000030f3c3cfff00fe
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 16578273207
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f30cccf303ff0323334032300400000070013037033
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 16578289527
noncomputable def c1475tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8b682d974082da0b65d016d865da9ac22daed4dd020b6bb537400009376a6b16d84dda9ac000000004000003b5371000000b65c4000265da9ac
noncomputable def c1475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c176cbb4d4045ea6ed356c17a9bb4d4045db2ed3500016cb880404a8000b255b60005b35000000022010001a9b8805b0a8000b25
noncomputable def c1475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536964308) c1475tll c1475tlr
noncomputable def c1475trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x80b656e8002000058a0008ed4d6e96d83b535ba22db6cba1a60b6db2e86982da00021648b6ea6e86982dba9ba1a56d80000382
noncomputable def c1475trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c160059b9c045e5da6cf6c179769b3c04580166e700080026abc045cdda6cf6c0e000120c04580004835b600026a7db05cdda6cf
noncomputable def c1475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569813534138) c1475trl c1475trr
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 598745286745) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcbb5376816c801676a76cbb5370000), (unpackWindows 7 3 5 0xb6c20b6916d6c16022c0020000), c1475t⟩
theorem c1475tll_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tll.values = true := by
  decide +kernel
theorem c1475tlr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tlr.values = true := by
  decide +kernel
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536964308) c1475tll c1475tlr (by decide +kernel) c1475tll_closed c1475tlr_closed
theorem c1475trl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trl.values = true := by
  decide +kernel
theorem c1475trr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trr.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569813534138) c1475trl c1475trr (by decide +kernel) c1475trl_closed c1475trr_closed
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 598745286745) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 16578289567
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f004c0d00c8001000003cc0f3001
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3f03fcc33c3c8cf2f3c8c3f
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 16629505207
noncomputable def c1477tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300dcc034f0c100c04f3013f30400013c004f0c00000000c03f300fc01
noncomputable def c1477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cbc0f2030cbcc32f0ccb3ccd000cb330dcf034330dcc337c032
noncomputable def c1477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1477tll c1477tlr
noncomputable def c1477trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf3333cc0cc3c33cf0cfcc3ef0cfbc03ef33c8003e030f83033
noncomputable def c1477trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33ffc3ff003ffc0ff033ff3c3f0ccff303fcf3cc303f0f0ff333f
noncomputable def c1477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1477trl c1477trr
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3f00), c1477t⟩
theorem c1477tll_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tll.values = true := by
  decide +kernel
theorem c1477tlr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tlr.values = true := by
  decide +kernel
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1477tll c1477tlr (by decide +kernel) c1477tll_closed c1477tlr_closed
theorem c1477trl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trl.values = true := by
  decide +kernel
theorem c1477trr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trr.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1477trl c1477trr (by decide +kernel) c1477trl_closed c1477trr_closed
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 16578369247
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33013c07001f00430103330cc00000c0c300001
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3330fc0ffc0c80f200f4c3d00cb0f2
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 16578369327
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf43cc00003000330001
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcf3300c833230cccf3
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 16578369347
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01f004301cc0400100000ccc333001
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30ccc3f03fc0f230f4032c0cb0f2
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 16578369427
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f403230cc0fc0003c0030f0001
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 16578369527
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c04303d03ff03ffc0000430fc00ff00fc00000003c0003f033fc
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc3033003fc30ff000c803f23c3f4f3fd3fff40ff2
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 16597585207
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8cfd3ff4c3d00003000004f3d
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcf3303383ce30cccf3
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 17877441527
noncomputable def c1484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfc3cf3f3c03f0c3cf0f03c000000c000f033c
noncomputable def c1484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbff2fcc80f2f3c8032f0c80013ff3ffc0c04332
noncomputable def c1484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1484tll c1484tlr
noncomputable def c1484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccccf330cfc333ccfcce3f3bf0ef038f0e333bfce
noncomputable def c1484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3f3fcfff3f0fc0ff
noncomputable def c1484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1484trl c1484trr
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1484t⟩
theorem c1484tll_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tll.values = true := by
  decide +kernel
theorem c1484tlr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tlr.values = true := by
  decide +kernel
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1484tll c1484tlr (by decide +kernel) c1484tll_closed c1484tlr_closed
theorem c1484trl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484trl.values = true := by
  decide +kernel
theorem c1484trr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484trr.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1484trl c1484trr (by decide +kernel) c1484trl_closed c1484trr_closed
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 17877441567
noncomputable def c1485tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10cf0f3cfcf0c3c000030000f3c3c
noncomputable def c1485tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e303bc0e3c380f2f0c8332fccbcf2
noncomputable def c1485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1485tll c1485tlr
noncomputable def c1485trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffccccf3f3cfc33333bcce30ccf33
noncomputable def c1485trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c1485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1485trl c1485trr
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1485t⟩
theorem c1485tll_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tll.values = true := by
  decide +kernel
theorem c1485tlr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tlr.values = true := by
  decide +kernel
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1485tll c1485tlr (by decide +kernel) c1485tll_closed c1485tlr_closed
theorem c1485trl_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485trl.values = true := by
  decide +kernel
theorem c1485trr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485trr.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1485trl c1485trr (by decide +kernel) c1485trl_closed c1485trr_closed
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 17893513207
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e00c8c32f0c8c0d0003c000007c0d
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30cfc3300ffc3f
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 17893593207
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30ccc3d0003c000004032
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 17909441327
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80320cc83cc00003000330001
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcf3333f8ffe30cccf3
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 17909441527
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32fff00010c07cfc0ff00fc00003c033f0ffc
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fcfff30fc0ff33ffffe30cfc3e0fc8c3ef3fbc33
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 17909441567
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c8301fff000100cbcfc0ff00fc00003c033f0ffc
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cff3ffc0fff0ccc3f33fcffefffbcfe30fbc3e0ff8c33
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 17912689207
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80320cc80cd000030000043cd
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff303fcf3333f8ffe30cccf3
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 21698249247
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd000430100340cc00003c000303cc
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fcc3300c80f20fc8c3f
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 21698257247
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33430100343cc00003c00330001
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0ff33fcc3300c80f20fc8c3f
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 21698329247
noncomputable def c1494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc3f00c0c03303c00000c0033033c0
noncomputable def c1494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc040010f333cc3f33001
noncomputable def c1494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1494tll c1494tlr
noncomputable def c1494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20ff73fd00c80fdc0f433dccf70fd
noncomputable def c1494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fff0ff33fcc3f0fcb3f230cc0ff
noncomputable def c1494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1494trl c1494trr
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1494t⟩
theorem c1494tll_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tll.values = true := by
  decide +kernel
theorem c1494tlr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tlr.values = true := by
  decide +kernel
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1494tll c1494tlr (by decide +kernel) c1494tll_closed c1494tlr_closed
theorem c1494trl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494trl.values = true := by
  decide +kernel
theorem c1494trr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494trr.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1494trl c1494trr (by decide +kernel) c1494trl_closed c1494trr_closed
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 21739841267
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032000040f01000c833cc0000003c000f3333cc
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fffc0cc00ff0c3fcc0fe0c0fb303e003f83033
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3300), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 21698257427
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0007c001f0ff003fcc0ff000010c3f3c3c03c0f003c000003f000c0f0330fc
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff30ff003ffc3f20c0cf00ff00fc80032c00c8ff01c3c07cf013c03703f2
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 21698249447
noncomputable def c1497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0fc0c0f03c0000300003033c0
noncomputable def c1497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc070010ff33fc0004c01
noncomputable def c1497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1497tll c1497tlr
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fff0ff33fcc3fcfc8c3303ff0f2c0c80f23f3430dcc34ccd00c83f2
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1497t⟩
theorem c1497tll_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tll.values = true := by
  decide +kernel
theorem c1497tlr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tlr.values = true := by
  decide +kernel
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1497tll c1497tlr (by decide +kernel) c1497tll_closed c1497tlr_closed
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 21698257447
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf010fc040f01000070001c3c0403fcc0ff303c00000003c030f00c3fc
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30ff0c0cc00ffc03fc03f2c0fcb30cd3003430cd000c8c3f2
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 21698329447
noncomputable def c1499tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0fc0ff03c3cf3003c00003c0033033c0
noncomputable def c1499tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04301cc04f0100070010ff33fcfff3c01
noncomputable def c1499tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1499tll c1499tlr
noncomputable def c1499trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbcfd3ff7ffd3cf7f3df0f433dccf4cfd
noncomputable def c1499trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ffc3fccffcfc8c3303cb0f20fc8c3f
noncomputable def c1499tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1499trl c1499trr
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1499t⟩
theorem c1499tll_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tll.values = true := by
  decide +kernel
theorem c1499tlr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tlr.values = true := by
  decide +kernel
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1499tll c1499tlr (by decide +kernel) c1499tll_closed c1499tlr_closed
theorem c1499trl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trl.values = true := by
  decide +kernel
theorem c1499trr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499trr.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1499trl c1499trr (by decide +kernel) c1499trl_closed c1499trr_closed
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 21701441467
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8000103c0403fc0000003c0300f0c3fc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fc00ff0c3fc303300fc830cecc338f033
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 21707841467
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf010fc040f01000070001c3c0403fcc0ff303c00000003c030f00c3fc
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fc00ffcc3383033c03fcc3f23003803f2000cb0032c0fc830ce
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 21717441467
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0f3cfcf00fc30f3c3c00003c000f033c
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c8c32f0c80010ff0ffcfff0301
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcef038ccef33bff2f3c83f23fc8c0e
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3f30cfc3330fc0ff
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 21733441467
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf01000c8f3fcfcff00001fc0f003fc0000003c03c0f033fc
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fc00ff0c3fcf0fffc3f8303300fc830fe3c3fbf033
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 21739841467
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f20c04032f0c8ffcfff00fc00003c00ff0001
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fcfff30fc0ff33ffffe30cfcfef0f8cfe3ffbc33
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 21743041467
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc8c3e00c80010c040f23ff3cfc0ff00fc00003c033f3ffc
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccfff0fc0fff3fcc33f0ccffe33fbcfefff8c3f
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 22981441227
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc3c1000000c0004032
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 22981441247
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc3c1000000c0004032
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 22981441267
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc3c1000000c0004032
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 22981441287
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03043c100c83cc000000c0330001
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0f30f3803330cc3f3
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 22981441327
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc3c1000000c0004032
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 22981441347
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc3c1000000c0004032
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 22981441367
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc3c1000000c0004032
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 22981441387
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3383c100c833203303cc000000c0c30001
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f33fcc0ff3ccc0f300ccc330ccccf3
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 22981441447
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30cc0ff0338032c0cb0cecf04c010f04001000003cc004fc1
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 22981441487
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc3c1000003c0004032
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 22981441547
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e0338c3303043c1000003c0004032
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 22981441587
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcc3303383ce03cc0010f040fc000003c0ff0032
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 22984649207
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc00d00000010f04032
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 22984729207
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c80ce30cc3c10000c00000403d
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 22987841207
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce30cc03200000010f0400e
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 22997441207
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33ccc333cccff303380320cc800100003000f043ce
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 23013441227
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fc0fe00cb032c3fb3c130043c10004000c000c0cc004fc1
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 23013441247
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff0fe00c80fe30cc3c1cf040010000c0cc004fc1
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 23013441267
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc3fb03203f8c333f043c1cf040010000c0cc004032
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 23013441327
noncomputable def c1525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c80fe30cc001000000c30303c1
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1525t⟩
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  decide +kernel
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 23013441447
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fc0fe00cb032c3f8fc10f073c1c00400030f0001f007fc1
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 23013441567
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe30cc3c10000c3c0004032
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 23013441587
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe30cc3c10000c3c0004032
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 23016649207
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc3303fc0fe00cb032c3f8fc10f073c1c004000c0000013004c0d
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 23016729207
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00c80fe30cc3c10003c000004c3d
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
