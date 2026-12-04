import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c1340M : Machine 4 := unpackMachine4 21806228657
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1340tll c1340tlr
noncomputable def c1340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe0c083c233fbffdf3f43fd3ff4002
noncomputable def c1340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3ffbffef0fccff
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340trl.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340trr.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 21807028657
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdf0c40f100c3c3030f0cfd
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffe33f83fe3ffbc3f
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 23084948657
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefff80f133f4c3c00c3c30f0c7cfd
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 24428948657
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd3ff40f130f4cfd03f03fc00c3c3030f3c31
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0f0cc3f0ff8ffefff80ff
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 24556948657
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd03fbc3100c3c3030f00f1
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fffff83c330fccff
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 24620948657
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfdf3f7c3100c3c3030f00f1
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83c303ffcff
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 24748948657
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf1ffc7f31f3f3ffcf0c40f1
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1346tll c1346tlr
noncomputable def c1346trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfe0ffbffd33f7cfd3ff4cfe
noncomputable def c1346trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346trl.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346trr.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 24940948657
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7ff1f0f40f1fff3c31fcc7cf1
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff8ffefff8cfef3f4ffdfff7cfe
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 25068948657
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdfff40f1f0f4cfd33f0ffc00c3c3030f3c31
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83f3f3f83fe3ffbc3f
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 25132948657
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7c3100c3c3030f00f1
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ffbffe0fcfcff
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 25196948657
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd33fbc3100c3c3030f00f1
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff83f3f0ffcff
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 25260948657
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff83f3f3fc3fe33f7cfdf0c4030f0c0c3c03c4ffe
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 25388948657
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c43f1f0f4cfc3ff03f000c3c3030f3c31
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffe0fcc3fe33fbcfe3ffbc3f
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 25452948657
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7ffd0fc7c3d33f4ffcf0c4c3c00c3c3033f00f1
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83f3f3f83fe3ffbc3f
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 25580948657
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff83f3f3fc3fe33f7cfdf0c4030f0c0c3c03c4ffe
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 51348657
noncomputable def c1355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c3130f0cfc00c3c300fc03fc
noncomputable def c1355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffe3ff7ffdf0f4cfdf3f4cfe
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1355t⟩
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  decide +kernel
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 3895188657
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd0fc7c3d33f4ffcf0c4c3c00c3c3033f00f1
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3fe3ffbffe03f8cfefff43c200fbcfe
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 16695188657
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd0fc7c3d03f4ffcf0c4c3c00c3c3033f00f1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3fe3ffbffe30f8cfe3ff7ffd0f0bcfe
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 119988657
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f4ffcf0c40f10fc0c3c00c3c3003c0cfc
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0fcfe0ff8ffefff43c2f3f43fd3ff4cfe
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 183988657
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe0f08cfe0ff4ffdfff7cfe
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 247988657
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe0f08cfe3ff7ffd030bcfe
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 439988657
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cffefffbcfe0f08cfe0ff8ffdf3f43fdfcf43f1ffc7c3d33f7ffd
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 503988657
noncomputable def c1362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c3ff030f0f3000c0c30f0c3f30
noncomputable def c1362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4ffcfcf0cfcf3f3ffc
noncomputable def c1362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1362tll c1362tlr
noncomputable def c1362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f7c3df3c43f1ffc7f3d
noncomputable def c1362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cffefffbcfefff43c233f83fe
noncomputable def c1362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1362trl c1362trr
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1362t⟩
theorem c1362tll_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tll.values = true := by
  decide +kernel
theorem c1362tlr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tlr.values = true := by
  decide +kernel
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1362tll c1362tlr (by decide +kernel) c1362tll_closed c1362tlr_closed
theorem c1362trl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362trl.values = true := by
  decide +kernel
theorem c1362trr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362trr.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1362trl c1362trr (by decide +kernel) c1362trl_closed c1362trr_closed
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 567988657
noncomputable def c1363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc33f3cfc3ff3c31
noncomputable def c1363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1363tll c1363tlr
noncomputable def c1363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfdffc7c3dfcf7cfd
noncomputable def c1363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fffe000c3fe0f08cfef3f8ffe
noncomputable def c1363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1363trl c1363trr
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1363t⟩
theorem c1363tll_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tll.values = true := by
  decide +kernel
theorem c1363tlr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tlr.values = true := by
  decide +kernel
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1363tll c1363tlr (by decide +kernel) c1363tll_closed c1363tlr_closed
theorem c1363trl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trl.values = true := by
  decide +kernel
theorem c1363trr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trr.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1363trl c1363trr (by decide +kernel) c1363trl_closed c1363trr_closed
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 631988657
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc33f3cfc3ff3c31
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1364tll c1364tlr
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fffe000c3fe33fbcfe3ffbffd0ff4ffd33f7ff1f0f7f3df3f43c2
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 759988657
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f4ffcf0c40f13fc0c3c00c3c3033c0cfc
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0ccfcfe0ff8ffefff43c2f3f43fd3ff4cfe
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 823988657
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f13fc40f1fff3c3133c4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8333f3f83fe3ffbffd0f083fd33f7cfd3ff4cfe
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 1079988657
noncomputable def c1367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c1367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c1367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1367tll c1367tlr
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccffefffbcfe0f08cfe0ff8ffdf3f43fdfcf43f1ffc7c3d33f7ffd
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1367t⟩
theorem c1367tll_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tll.values = true := by
  decide +kernel
theorem c1367tlr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tlr.values = true := by
  decide +kernel
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1367tll c1367tlr (by decide +kernel) c1367tll_closed c1367tlr_closed
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 1143988657
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7c31fcc4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccffefffbcfe0f08cfe0ff8ffdf3f43fdfcf43f1ffc7c3d33f7ffd
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 1207988657
noncomputable def c1369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc33f3cfc3ff3c31
noncomputable def c1369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1369tll c1369tlr
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccffefffbcfe0f08cfe0ffbffd0ff4ffd33f7ff1f0f7f3df3f40c2
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1369t⟩
theorem c1369tll_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tll.values = true := by
  decide +kernel
theorem c1369tlr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tlr.values = true := by
  decide +kernel
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1369tll c1369tlr (by decide +kernel) c1369tll_closed c1369tlr_closed
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 1271988657
noncomputable def c1370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc33f3cfc3ff3c31
noncomputable def c1370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1370tll c1370tlr
noncomputable def c1370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfdffc7c3dfcf7cfd
noncomputable def c1370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccffe33fbcfe0ffbffe
noncomputable def c1370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1370trl c1370trr
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1370t⟩
theorem c1370tll_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tll.values = true := by
  decide +kernel
theorem c1370tlr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tlr.values = true := by
  decide +kernel
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1370tll c1370tlr (by decide +kernel) c1370tll_closed c1370tlr_closed
theorem c1370trl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370trl.values = true := by
  decide +kernel
theorem c1370trr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370trr.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1370trl c1370trr (by decide +kernel) c1370trl_closed c1370trr_closed
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 3896788657
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f4ff1ffc7cf103c4cf10fc7ffcf3f0ffcf0f0030f0c0c3c33f3c31
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcffff8ccfcffbcfe0ff8ffec3f83f2c0f8ffdf3f43fdfff4cfe
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 16696788657
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe3ffbffef0f8cfe3ff7ffd0fcbcfe
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 121588657
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df0c40f10fc4cfc0ff0c3c00c3c3003f0ffc
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c3f3f83fe3ff83f203f8ffdf3f43fdfff4cfe
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 185588657
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe0fc8cfe0ff4ffdfff7cfe
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 249588657
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe03f8cfe3ff7ffd0fcbcfe
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 441588657
noncomputable def c1376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c1376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c1376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1376tll c1376tlr
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffefffbcfe0fc8cfe0ff8ffdf3f43fdfcf43f1ffc7c3d33f7ffd
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1376t⟩
theorem c1376tll_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tll.values = true := by
  decide +kernel
theorem c1376tlr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tlr.values = true := by
  decide +kernel
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1376tll c1376tlr (by decide +kernel) c1376tll_closed c1376tlr_closed
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 505588657
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3df0c433103c4c3c33f0cf000c3c303fc0ffc
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0fcfe0ff8ffefff43f2f3f43fd3ff4cfe
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 569588657
noncomputable def c1378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc33f3cfc3ff3c31
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1378tll c1378tlr
noncomputable def c1378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfdffc7c3dfcf7cfd
noncomputable def c1378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fffe030c3fe0fc8cfef3f8ffe
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1378t⟩
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tll.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tlr.values = true := by
  decide +kernel
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trl.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trr.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 633588657
noncomputable def c1379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc33f3cfc3ff3c31
noncomputable def c1379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1379tll c1379tlr
noncomputable def c1379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfdffc7c3dfcf7cfd
noncomputable def c1379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cffe33fbcfe0ffbffe
noncomputable def c1379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1379trl c1379trr
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1379t⟩
theorem c1379tll_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tll.values = true := by
  decide +kernel
theorem c1379tlr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tlr.values = true := by
  decide +kernel
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1379tll c1379tlr (by decide +kernel) c1379tll_closed c1379tlr_closed
theorem c1379trl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trl.values = true := by
  decide +kernel
theorem c1379trr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trr.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1379trl c1379trr (by decide +kernel) c1379trl_closed c1379trr_closed
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 761588657
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8cfe0ff4ffdfff7cfe
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 825588657
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8cfe0ff4ffdfff7cfe
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 889588657
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8cfe0ff4ffdfff7cfe
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 1081588657
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7c3103c43f130f0cfc00c3c300fc0ffc
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8cfe0ff4ffdfff7cfe
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 1145588657
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8cfe0ff4ffdfff7cfe
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 1209588657
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8cfe0ff4ffdfff7cfe
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 1273588657
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8cfe0ff4ffdfff7cfe
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 16698388657
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffffe03fc3fe03f8cfe3ff83c233f7cfdf0c4030f0c0c3c03c4c3e
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 123188657
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcf0c40f10fc0c3c00c3c3003c0cfc
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe0f08cfe33f7cfdfff7cfe
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 187188657
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4cfc00c3c3030f0ffc
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030ff8ffefff8cfef3f7ffd0f0bcfe
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 251188657
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0c0c3fe03083c23ff80f133f4c3c00c3c30f0c7cfd
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 443188657
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83030ff8cfef3f8ffefff7cfd3ff7f3dffc7c3d33f43c2
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 507188657
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc4031f0c7cfc3cf3f3cfff0c3cf3c3ff03cc003030c3c30fcc3c3c
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cffefffbcfe0f08cfe0ff8ffd33f7cfdfcf7cf1ffc7c3d03f7ffd
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 571188657
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fff80030ff8cfef3f8ffe0008ffdfff4cfdf0f7f3df3f43c2
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 635188657
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3033ffbcfe0ffbffe0f08ffdfff4cfdf0f7f3df3f4cfe
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 763188657
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333ffbffe0f0bcfd0ff43fe03c4c3cf0c4cf000c3c303fc0cfd
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 827188657
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7c3103c4cf1f0f3cfc00c3c3030f3ffc
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffe0f08cfe33f7cfdfff7cfe
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 1083188657
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7ffcf0c7cfcfcf0cfc3ff3c3cffc0c3c03c0030f0c3f30f3c0f3c
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccffefffbcfe0f08cfe0ff8ffd33f7cfdf0f7cf10fc7ff1fcf7ffd
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 1147188657
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83330ff8cfef3f8ffefff7cfd3ff7f3dffc7c3d33f43c2
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 1211188657
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83330ff8cfef3f8ffe0308ffdfff4cfdf0f7f3df3f43c2
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 1275188657
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f33ffbcfe0ffbffe0f08ffdfff4cfdf0f7f3df3f4cfe
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 16699988657
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33fc3fe33fbcfe3ff83f233f7cfdf0c4030f0c0c3c03c7c3e
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 124788657
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7c3103c40fc00c3c3030f03fc
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefff80fef3f4ffd0fc83fe
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 188788657
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83c30ff83fd0fc8ffe33f40f103f4c3c00c3c30f0c7cfd
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 252788657
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0f0c3fe0fc80fe3ff80f133f4c3c00c3c30f0c7cfd
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 444788657
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f0c7f31f3f0f3cfcf3ffc30f3cf0ffc033000c3c30fcc3c3c
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83c30ff8cfef3f8ffefff7cfd3ff7f3dffc7c3d33f43f2
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 508788657
noncomputable def c1406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffefff83f2f3f43fd0ff80f1f0c43313fc0030f0c0cf030f0cfd
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  decide +kernel
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 572788657
noncomputable def c1407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fff80c30ff8cfef3f8ffe0cc8ffdfff4cfdf0f7f3df3f43f2
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1407t⟩
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tl.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407tr.values = true := by
  decide +kernel
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 636788657
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1fcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c3033ffbcfe0ffbffe0fc8ffdfff4cfdf0f7f3df3f4cfe
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 764788657
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c3030f0ffc
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfefff43f233f83fe
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 828788657
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe3ff43f23ff80f133f4c3c00c3c30f0c7cfd
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 892788657
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe0fc8cfe3ff80f133f4c3c00c3c30f0c7cfd
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 1084788657
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c43f130f0cfc00c3c300fc0ffc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfef3f7ffd0fcbcfe
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 1148788657
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4cfc00c3c3030f0ffc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfef3f7ffd0fcbcfe
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 1212788657
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30fc83fe3ff80f133f4c3c00c3c30f0c7cfd
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 1276788657
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f30fc83fe3ff80f133f4c3c00c3c30f0c7cfd
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 1404948657
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4ffd30f40f1c3c4cfdcff30fc0ff0c3c00c3c3003f3c31
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3f0ffc3cf3fffe0f0f3fec3f83fe3ffb3c3
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 1532948657
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4ffd30f40f1c3c4cfdcff30fc0ff0c3c00c3c3003f3c31
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3f0ffc3cf3fffe0f0f3fec3f83fe3ffb3c3
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 1596948657
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f70f1f0c40f130f73fcc3f03fc30f0030f0c003c03f0c31
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33ffc3033c3cfcf0fffe0f0f3fec3f83fe3ff8fc3
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 1724948657
noncomputable def c1419tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fc0fcf0ff3cffcf0303c000c3f03003cc00f3c
noncomputable def c1419tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0f3fcfcff0c3fc3c3f3f0fc00ff3c3fc
noncomputable def c1419tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c1419tlll c1419tllr
noncomputable def c1419tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc40cf10cfc4f031f3ff0fffcffff000f1
noncomputable def c1419tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f430fdcc3f7303d0ffc4fff1fffc7f03d
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1419tlrl c1419tlrr
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1419tll c1419tlr
noncomputable def c1419trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03fbfffd303f83ffd0cff733fdfcff73ffd
noncomputable def c1419trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff8f3fefcffbc3fefc3f803fe30ff833fe
noncomputable def c1419trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1419trll c1419trlr
noncomputable def c1419trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0ff3c303f0c33c3f3ff8fffeffff8f3c3
noncomputable def c1419trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3c3fcf3ff3ff3cffff0c33cf3cf3c0fcf
noncomputable def c1419trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65475) c1419trrl c1419trrr
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 6 3 2 0xfcf0fc300), c1419t⟩
theorem c1419tlll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlll.values = true := by
  decide +kernel
theorem c1419tllr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tllr.values = true := by
  decide +kernel
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c1419tlll c1419tllr (by decide +kernel) c1419tlll_closed c1419tllr_closed
theorem c1419tlrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrl.values = true := by
  decide +kernel
theorem c1419tlrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrr.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1419tlrl c1419tlrr (by decide +kernel) c1419tlrl_closed c1419tlrr_closed
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trll.values = true := by
  decide +kernel
theorem c1419trlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trlr.values = true := by
  decide +kernel
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1419trll c1419trlr (by decide +kernel) c1419trll_closed c1419trlr_closed
theorem c1419trrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrl.values = true := by
  decide +kernel
theorem c1419trrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrr.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65475) c1419trrl c1419trrr (by decide +kernel) c1419trrl_closed c1419trrr_closed
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 1916948657
noncomputable def c1420tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c1420tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3f3c03f3c3ccfc3ff030f0f3c
noncomputable def c1420tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c1420tlll c1420tllr
noncomputable def c1420tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f0c7f3103c4ffcf3f03fccff3ffc
noncomputable def c1420tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f4ff1f3c43f1cfc7ff1
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1420tlrl c1420tlrr
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1420tll c1420tlr
noncomputable def c1420trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbffd33f7cfd3ff40fe
noncomputable def c1420trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fc030c0f0033ffbffe000cc03
noncomputable def c1420trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1420trll c1420trlr
noncomputable def c1420trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03cfc3fc0c3c3cf0ffc3
noncomputable def c1420trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3ff0f0c3f30f3c3c3cf
noncomputable def c1420trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1420trrl c1420trrr
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1420t⟩
theorem c1420tlll_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlll.values = true := by
  decide +kernel
theorem c1420tllr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tllr.values = true := by
  decide +kernel
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c1420tlll c1420tllr (by decide +kernel) c1420tlll_closed c1420tllr_closed
theorem c1420tlrl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlrl.values = true := by
  decide +kernel
theorem c1420tlrr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlrr.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1420tlrl c1420tlrr (by decide +kernel) c1420tlrl_closed c1420tlrr_closed
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trll_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trll.values = true := by
  decide +kernel
theorem c1420trlr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trlr.values = true := by
  decide +kernel
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1420trll c1420trlr (by decide +kernel) c1420trll_closed c1420trlr_closed
theorem c1420trrl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trrl.values = true := by
  decide +kernel
theorem c1420trrr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trrr.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1420trrl c1420trrr (by decide +kernel) c1420trrl_closed c1420trrr_closed
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 2044948657
noncomputable def c1421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff00fc00c3c3030f30fc
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f70f1fff3c3103c4c3d
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1421tll c1421tlr
noncomputable def c1421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfefff40fec3fbcfe
noncomputable def c1421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fff30fcf3f33fcc3cf
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1421t⟩
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tll.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tlr.values = true := by
  decide +kernel
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421trl.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421trr.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 2108948657
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4ffd30f40f1c3c4cfdcff30fc0ff0c3c00c3c3003f3c31
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cff3ffcf3cf0fccffefff83fe03fb0fecffb3f3
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 2172948657
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfef3f4ffd30f40f1c3c4cfdcff30fc0ff0c3c00c3c3003f3c31
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cff3ffcf3cf0fccffefff83fe33fbcfecffb3f3
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 2236948657
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f70f1f0c40f130f73fcc3f03fc30f0030f0c303c03f0c31
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fff3333c3cfcfcfffe0fcf3fec3f83fe3ff8ff3
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 2364948657
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc40ffc0fff0f0310c0f003fc000c3f03003fc033fc
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff303f3c33fe03ff83ffe0fff4fffd3c3f433fd3cff403fe
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 2428948657
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10c3f43ffc3c0c400f100ff033fc000c3f0300c0f00ffc
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0ffe0fff80ff33fff403fe0cff4f3fd0fff433fe
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 2556948657
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4ffd30f40f1c3c4cfdcff30fc0ff0c3c00c3c3003f3c31
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3fcfff3cf3fffe0fcf3fec3f83fe3ffb3f3
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 2621268657
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c03fd03f0833fe3c0c400f1000c3f0300c0f0f0fd
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 2621588657
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd3c0c400f1000f4303c000c03030fc0c00031
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0003c00cf00f3c0fc200ff400c200f0833fe
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 2) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 2621908657
noncomputable def c1430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fff3fffc3cff0f0fcfc3f3f3fc3fcf00f3c0fcf00f30000c3f0300c0f3ff3c
noncomputable def c1430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f4c0fdfffc7f03df03f7f3f10ffc433f1003c40cf13cfc4fff1
noncomputable def c1430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1430tll c1430tlr
noncomputable def c1430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff0bffc203f08f3c2fcf083fc2ffff4cffdf3ff7f3fd30ff7c3fd03ff433c2
noncomputable def c1430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c0fcf3cf3ff3cf0ff3cfffeffff8f3fefc3f833fefcff833cf
noncomputable def c1430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1430trl c1430trr
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1430t⟩
theorem c1430tll_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tll.values = true := by
  decide +kernel
theorem c1430tlr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tlr.values = true := by
  decide +kernel
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1430tll c1430tlr (by decide +kernel) c1430tll_closed c1430tlr_closed
theorem c1430trl_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430trl.values = true := by
  decide +kernel
theorem c1430trr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430trr.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1430trl c1430trr (by decide +kernel) c1430trl_closed c1430trr_closed
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 2) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 2622068657
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff80fcf03ff4f0fd00ff40fc203cc4303c3c0c433f0000c3f0300ffc000f1
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 2622228657
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc400f10f0f0f0313f0c7f3f0fffc3fc30000c3f030ffcc0303c
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe03f3c0f0203f0833fe3fff400023f3f403fd03ff40c02
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 2622708657
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe03f3cf0fd00ff40ff20cff0f031000c3f0300c0f000f1
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 2623028657
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c03fd03fc833fe3c0c400f1000c3f0300c0f0f0fd
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 2623188657
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd3c0c400f1f00f4303c000c33030fc0c3c031
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc8f0f2fc3c8c3fd3c3f7f0fd00ff7c3fd
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1435tll c1435tlr
noncomputable def c1435trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0cff8f3fefcff8fff2fcfc80ff20ffcbfff2
noncomputable def c1435trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3c3fcf3ff3ff3cffc33c33cf3cf3c0fcf
noncomputable def c1435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c1435trl c1435trr
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435trl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435trl.values = true := by
  decide +kernel
theorem c1435trr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435trr.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c1435trl c1435trr (by decide +kernel) c1435trl_closed c1435trr_closed
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 2623508657
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff10fff0f031003c4303c000c3f03003fc033fc
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c33fe0fff8fffd00ff4f3fd03ff40ff2
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 2) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 2623668657
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4f031003c433fc000c3f0300c0f03ffc
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c33fe0fff8fffd00ff4f3fd03ff40ff2
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 2) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 2623828657
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe03f3c03fd03ff40ff23c0c400f1000c3f0300c0f0f0fd
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 3964948657
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4ffd30f40f1c3c4cfdcff30fc0ff0c3c00c3c3003f3c31
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3f0ffc3cf3fffe0f0f3fec3f83fe3ffb3c3
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 4092948657
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe33f7cfd03fbc3100c3c3030f00f1
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfff0c3cf3f3c3c3cff8ffefff8fc3
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 4284948657
noncomputable def c1441tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c1441tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc7f31f3f3ffcf0c40f1
noncomputable def c1441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1441tll c1441tlr
noncomputable def c1441trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03fb0fe33f8ffdfcf4cfdf3f7ffd
noncomputable def c1441trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfff0c3cf3f3c3c3cff8ffefff8fc3
noncomputable def c1441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1441trl c1441trr
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1441t⟩
theorem c1441tll_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tll.values = true := by
  decide +kernel
theorem c1441tlr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tlr.values = true := by
  decide +kernel
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1441tll c1441tlr (by decide +kernel) c1441tll_closed c1441tlr_closed
theorem c1441trl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441trl.values = true := by
  decide +kernel
theorem c1441trr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441trr.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1441trl c1441trr (by decide +kernel) c1441trl_closed c1441trr_closed
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 4476948657
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc400f10f0f0f0313f0c7f3f0fffc3fc30000c3f030ffcc0303c
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc303f3c00030300c0f030cff80ffe3f3f4fffd00ff83ffe
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 4604948657
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdfff7c3df0c40f133f7cfc3ff0c3c00c3c3033f3ffc
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fff30fccff30f3f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 4668948657
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbcfd3ff7ffdf0c40f100c3c3030f0cfd
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fff30f3cfcffff83f30ffb3fe3ff8ff3
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 4732948657
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fbcfd03fb0fef0c40f100c3c3030f0cfd
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fff30f3cfcffff83f30ffb3fe3ff8ff3
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 4924948657
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfd0fc7c3103c7c3d3ff0cfc0ff03f000c3c3030f3ffc
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcfffcc3f33fcc3cf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 4988948657
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4f031003c433fc000c3f0300c0f03ffc
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c3ffe03fcc33fe3cff4fffd00ff80ffe
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 5116948657
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe33f7cfd03fbc3100c3c3030f00f1
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfffcc3cf3f3c3f3cff8ffefff8ff3
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 5244948657
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f8ffd03f8cfdc3c4c3df3f7c310ff33fc03f0030f0c0c3cc3f00f1
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33c00f033c3cf3f0c3c3cf0fffecff8ffe000ffc3
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 5436948657
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffef3f43fecff80f1c3c4c3c00c3c30f0c4cfd
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfff0c00f0f0f3c33f0c0cf
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 5564948657
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0000c000f0033c00f13c3f4303c000c3f0303c0c433fe
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 5756948657
noncomputable def c1452tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc40f1fff3f3cf3f3c31f0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1452tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe3ffbcfefff4cfe0ff8cfdf3f7c3df3c7ff1fcf4ffd
noncomputable def c1452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1452tll c1452tlr
noncomputable def c1452trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc30f0c0c3c30f3c33c0c303cc0cc03000f003f00ff03
noncomputable def c1452trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3f30f3c3fc0fc03cc0f0c3ff0f
noncomputable def c1452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1452trl c1452trr
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1452t⟩
theorem c1452tll_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tll.values = true := by
  decide +kernel
theorem c1452tlr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tlr.values = true := by
  decide +kernel
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1452tll c1452tlr (by decide +kernel) c1452tll_closed c1452tlr_closed
theorem c1452trl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452trl.values = true := by
  decide +kernel
theorem c1452trr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452trr.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1452trl c1452trr (by decide +kernel) c1452trl_closed c1452trr_closed
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 5948948657
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fecff8ffd33f7cfdfff7c3103c4c3c00c3c3030c70f1
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cff3ffcc3f3fff8033cfcc00f
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 6076948657
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc333ff83fecffbffe33f40f1c3c4c3c00c3c30f0c7cfd
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03cff30fcf3f3ffcf0cf
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 6204948657
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4f031003c4303c000c3f030003c030fc
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c00333c3f430fe0cff8000f
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 2) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 6268948657
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf000cc000f0033c00f13c3f4303c000c3f0303c0c433fe
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 6396948657
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe00cf3fef3f43fe3ff80f1c3c4c3c00c3c30f0c4cfd
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f3c3cc3f33fcc0cf
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 7740948657
noncomputable def c1458tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f0ff3cffcf0f0fc0c0f00f3c000c3f03003cc03f3c
noncomputable def c1458tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc433f13cfc7f3f13c0c400f1fcff0fffcffff00cf1
noncomputable def c1458tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1458tll c1458tlr
noncomputable def c1458trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff8f0fefc3f833fefc3f7f3fdfffc7f03d3c3f7fffd
noncomputable def c1458trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf03f3c3fcf3ff3cf3cf3fffbfffe0cf3ff3cf
noncomputable def c1458tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1458trl c1458trr
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1458t⟩
theorem c1458tll_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tll.values = true := by
  decide +kernel
theorem c1458tlr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tlr.values = true := by
  decide +kernel
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1458tll c1458tlr (by decide +kernel) c1458tll_closed c1458tlr_closed
theorem c1458trl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458trl.values = true := by
  decide +kernel
theorem c1458trr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458trr.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1458trl c1458trr (by decide +kernel) c1458trl_closed c1458trr_closed
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 9021268657
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff80fcf03ff4f0fd00ff40fc203cc4303c3c0c433f0000c3f0300ffc000f1
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 2) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 9021588657
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf03f08f0fd03ff433fe03cc4303c3c0c433f0000c3f0300ffc000f1
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 2) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 9022068657
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fe03f3c0ffd003c4f0fd03f08303c3c0c433f0000c3f0300ffc00f31
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
