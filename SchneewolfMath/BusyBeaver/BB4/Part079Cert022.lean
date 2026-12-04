import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c1413M : Machine 4 := unpackMachine4 14466351287
noncomputable def c1413t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00fc03f0cbc3d30c80f200f7c0c00c7c000000c003030c3d
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1413t⟩
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  decide +kernel
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 14466351327
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc3ff0f7c3203cbc0c00c400c0003c003030c3d
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 14466351347
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330ffc32f0f4c3203c803100f4c0c0003c00f030c3d
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 14466351387
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc0f230cbc32f00cc3d00c403d30300003003c00f033c3d
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 14466351527
noncomputable def c1417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c1417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c43fc03f0cfcf3f0ffc
noncomputable def c1417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1417tll c1417tlr
noncomputable def c1417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303cbcf2ffcbc32f0f4f3dfcf7f32
noncomputable def c1417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff30ffc330fcf3f
noncomputable def c1417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c1417trl c1417trr
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1417t⟩
theorem c1417tll_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tll.values = true := by
  decide +kernel
theorem c1417tlr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tlr.values = true := by
  decide +kernel
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1417tll c1417tlr (by decide +kernel) c1417tll_closed c1417tlr_closed
theorem c1417trl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417trl.values = true := by
  decide +kernel
theorem c1417trr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417trr.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c1417trl c1417trr (by decide +kernel) c1417trl_closed c1417trr_closed
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 14466351587
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fc0f2f00c0fff0f403130f4c3c0003c00f0f3c32
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 14616751207
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0330fcc0ef0c80f2f038c3df0f40310003c0000f4c32
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 14648751207
noncomputable def c1420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3f30fbc3203cbc3e33f7c3d03f40310003c0030f7cfd
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1420t⟩
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  decide +kernel
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 14872751207
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df0f433d3cf7c310003c0000c4c3d
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccce03c8cf2f3cbcce
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 14875951207
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x571238200018942478000004538201ef2ad6b8407bd6b5ae100012848e08003800adbd01ee5c4ab076d4800028100000000400077800050800000008a0407be255ae1
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3cab8bcb000f5ae2f2c0038002797000e5c4a1b8fb68000483000f8942f2c003e255c5e000f2ad717807d80006aa00015ae2478fb68005c2601f602e24d8003d6b5c5e
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78350622) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ae255c00b8ad6b2ad712a9712c4a000140010000), (unpackWindows 4 3 5 0x1f67db40038000), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78350622) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 14879151207
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf4c3df0f433df3000310003c003303c31
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f333bcce03c8cf2f3cbc33
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 14904751207
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff3fbc3303cbffdf0c8cfe0ff4c3df0f40310003c00f0c4ffd
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 15106351227
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4031c0c4ccc0003c00c033ccc
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccf2f0c80f2c3cbcf2
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 15106351327
noncomputable def c1426tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03000c3033cc00003c00fc03fc0
noncomputable def c1426tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7fcc00c7ccc3c33f0c3330fcc
noncomputable def c1426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1426tll c1426tlr
noncomputable def c1426trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2ffcbf323cf7f3df0c80f2
noncomputable def c1426trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c1426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1426trl c1426trr
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1426t⟩
theorem c1426tll_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tll.values = true := by
  decide +kernel
theorem c1426tlr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tlr.values = true := by
  decide +kernel
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1426tll c1426tlr (by decide +kernel) c1426tll_closed c1426tlr_closed
theorem c1426trl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426trl.values = true := by
  decide +kernel
theorem c1426trr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426trr.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1426trl c1426trr (by decide +kernel) c1426trl_closed c1426trr_closed
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 15106351347
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f7ccc0003c003330031
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccf2fcf7c3203cbcf2
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 15106351387
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf403130f7c3df300ccc0003c003303ccc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff3cbc33f0c80f233c8c3f
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 15106351527
noncomputable def c1429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fc0f0f3cc00003c00fc003c0
noncomputable def c1429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f433130f7ffcf3f03fc3ff0031
noncomputable def c1429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1429tll c1429tlr
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fffccc3f3cfff33ffcbc3303cbf3df0cbf32f3cbcf3
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429tll_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tll.values = true := by
  decide +kernel
theorem c1429tlr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tlr.values = true := by
  decide +kernel
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1429tll c1429tlr (by decide +kernel) c1429tll_closed c1429tlr_closed
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 15106351587
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30fc0f2f0cc3fff0f403130f4cfc0003c00f3f3c32
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 15256751207
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3d0003c0000c7c3d
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccce03c8cf2f3cbcce
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 15263151207
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3df0cbc3d0cf4f3df3000310003c003300c3d
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff33bc3333cbcf23338c3f
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 15288751207
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccc3f33fbc3203cbcfe3ff7c3d0ff40310003c0030f7ffd
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 15298351327
noncomputable def c1434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfc3203c8c3f30f7c0c00c400c0003c003033c3d
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  decide +kernel
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 15298351527
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfcff03c3cfcf3cc00003c00fc003c0
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f40310ff0ffcfff0331
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1435tll c1435tlr
noncomputable def c1435trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccfcf2f0cbf3203cbff2
noncomputable def c1435trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c1435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1435trl c1435trr
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435trl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trl.values = true := by
  decide +kernel
theorem c1435trr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435trr.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1435trl c1435trr (by decide +kernel) c1435trl_closed c1435trr_closed
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 14466359287
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00cc3fc00c0f2000cc0300f4c0c00c7c000000c000030c3d
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 14466359327
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f40f2f00cc0c0003c000030031
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 14466359347
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fcc3d03c8c0330300310003c00003003d
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 14466359387
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f300c0f2000fc0300f4c0c00c7c000000c000030c3d
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 14466359527
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4c3c3cf00fcf3003c00003c00fc03fc0
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30ffc330ffc0330f4f3d03cbf03
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 14466359547
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f40f2f00c0310003c0030f0c3d
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 14466359587
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03cbc0330fc0310003c0030f0c3d
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 14616759207
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fc00e3038c0300f4c3d0003c0000c40f2
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 14648759207
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3ef00cc3d0003c0000c40fd
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 14872759207
noncomputable def c1445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fccf3f3cfcce03c8ccef0ccf3df0f433df0c4000f00003130f7f3d
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  decide +kernel
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 14875959207
noncomputable def c1446tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc7f331fc0c4fc31ff0c4ff00000c4fc0000000f0003cc00f031
noncomputable def c1446tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f400323ffc7fff10c0f7fcf13cfc7f0f1ffcc4f0f13f3c7f3f1
noncomputable def c1446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1446tll c1446tlr
noncomputable def c1446trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf38f3ce3c3383cce3f3380f0e0fc38030e003c80c0e0cc3830ce
noncomputable def c1446trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fcf3330fcccff330f0ccfc333ff3830333c0cc3333
noncomputable def c1446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1446trl c1446trr
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1446t⟩
theorem c1446tll_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tll.values = true := by
  decide +kernel
theorem c1446tlr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tlr.values = true := by
  decide +kernel
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1446tll c1446tlr (by decide +kernel) c1446tll_closed c1446tlr_closed
theorem c1446trl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446trl.values = true := by
  decide +kernel
theorem c1446trr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446trr.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1446trl c1446trr (by decide +kernel) c1446trl_closed c1446trr_closed
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 14879159207
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433df3000310003c003303c31
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3f0cfcf3ff0cccf303c8ccef33bcf3
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 15106359227
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fccf203cb0f2f3c8c3d00c70313330000f00300cf333c3d
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 15106359327
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310c30ccc3f33cc00003c00fc03fc0
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffff330fff333cf40f2f0cfcf3
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 15106359347
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33130f43cc3f30031f303fc00003c00fc00ccc
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcff3ffccc3ffccccf33cf40f2f0cfcf3
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 15106359387
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x310cc43ccff00ccc3f30cc0f303f000003c000300fc0
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f3cffff3f3ccff330fc333fccc0f20cf4f3df0cccf3
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 15106359527
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cfc0ff0ffcf3003c00003c00fc03fc0
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff3cfff330ffc3330f4f3d03cbf33
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 15106359547
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c4c3df0f4cfc0003c00f0f3cfc
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc0f20ff4ffdfff7c33
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 15106359587
noncomputable def c1454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cbc3330fc0310003c0033f0c3d
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  decide +kernel
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 15256759207
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03c833130f433df303fc00003c00fc00031
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcff3ffccc3ffccccf30f38fcef0cfcf3
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 15263159207
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf40f200c4c3d0cf7cc03f03f000003c003303fc0
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfcf3f3fcfff330fff3333cfc330f38fce0ccfcf3
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 15298359327
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f33fcc3d03cbc333033c0c0003c000030031
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 15298359527
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfcfcf0cfc0ff03c0ff03f000003c00f303c3c
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffffccc3f3cffc33fcccf3d0cc4c3d03cbcf3
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 14082375227
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3d03c80cc0003c000030031
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 14082375247
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f03c8c3f0cf403d30f4f3d00c7cc00333f000003c000300331
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 14085575267
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f200380310003c000330c3d
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 14088775267
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f200380310003c000330c3d
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 14101575267
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f200380310003c000330c3d
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 14104775267
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f200380310003c000330c3d
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 14117575267
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc0f3000cc3c03f000000c00f0000c0
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00f833e30fcf3d00f4c3d0cf40f2
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 14120775267
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200f80fe00c4c310003c000330c3d
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 14133575267
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cf8c3f03c8c3d3cf403e00c7cc00333f000003c000300331
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 14139975267
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f200f80310003c000330c3d
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 14082375287
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cc0f3000cc3c03f000000c00f0000c0
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfcf3d00f4c3d0cf40f2
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 14082375327
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f4f3d03cbcc003303000003c00fc00031
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 14082375347
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f30f4f3d03c80cc00c7f000003c00f300331
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 14210375367
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f3000cc00c40c00003c00fc00cc0
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f03c8cc330fcf3d30f433dccf4332
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 14338375367
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc40331003333cc03f3000ccc0330330c03c300f0000000330000c3003cc0
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f0ccfcc03f0c30c3cc30c0fc0332003c8c33d0c0f4033d0ccf40cf2
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 14466375367
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0c300cc00c7cc00003c00fc0000c
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfccc330fcc0300c833203c8f03
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 14530375367
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfccc330fc3320cf4f3d03c833103300310300000f003f00f300c3d
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 14658375367
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f3000cc00c40c00003c00fc00cc0
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0f20cf4f3d0cc8cc3
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 15106375367
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff330fc33203c8cf30f300310003c000330c3d
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 15170375367
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331ff000cc00c7cc00003c00fc003c0
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcff330fc0f23cf43fd0cc8cf3
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 14146375387
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03c8c3d3cf430300c7cc00333f000003c000300331
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 14210375387
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03c83f20c0c03103c7c0c0003c000330c3d
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 14274375387
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20c0c0310003c000330c3d
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 14338375387
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4cc0f3000cc3c03f000000c00f0000c0
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f03c830330f433d3cf40c3
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 14466375387
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3cf40f20c0c0cc00c7f000003c00f300c3d
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 14530375387
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3cf40f20c0c0cc00c7f000003c00f300c3d
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 14658375387
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc0033cf40f20c0c0cc00c7f000003c00f300c3d
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 14786375387
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fcf3d30f433d03c8031f3000cc0300000f003f003300331
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 14914375387
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c3d3333ccc00c4cc0f303f000003c0003000cc
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f03c8cf20cf4f3dfcf4333
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 14978375387
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c3d3333ccc00c4cc0f303f000003c0003000cc
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f03c83330cf4f3dfcf4cf3
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 15106375387
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03c8c3d3cf433300c7cc00333f000003c000300331
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 15170375387
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7f0c0333cc00003c00fc03c0c
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3f3cfc3f230f4f3d03c8333
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 15234375387
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3cf40f20ccc0cc00c7f000003c00f300c3d
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 15298375387
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f0cccf3d03c80f300c7fc00333f000003c00f300c3d
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 14082375427
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3d03c80fc0003c0030f0031
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 14082375447
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f40f203f0000f000031
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 14088775467
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0e30ffcf203c8cf23038c3d00c703133f0000f0000fcf3f3c3d
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 14104775467
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf0e30fc0f230f4f3d303833103f00310300000f003f00f30003d
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 14111175467
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310303cc003f0f000000c00f003f00
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3c3803f30fc0f200f4c3d3cf4c0e
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 14117575467
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f230f80310003c0003f0c3d
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 14120775467
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33fbcfe30fbc3d03cbc3ef0c7cfc00c40fc0003c0033f0c3d
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 14133575467
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f230f80310003c0003f0c3d
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 14136775467
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7fc003f3cc00003c00fc003c0
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3e30fc0f230f4f3d03f4c3e
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 14082375487
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f40f203f0000f000031
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 14082375527
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f3cf433130f40f203f03c0ff03f000003c00f300031
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 14082375547
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fcfff00fc0003c00f0f3cfc
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f230f4cfd3ff43f2
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 14111175567
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c3cfcf00fc0300cc00003c00fc03cc0
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3f0cfcf3f03c83f230f433d3cf4cce
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 14146375587
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20f0c0310003c0003f0c3d
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 14210375587
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7fc003f3cc00003c00fc003c0
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3c330fc3fd30f4f3d03f40f2
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 14338375587
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f20f0cc3f03f00310003c0030f0c3d
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 14466375587
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03c8c3d3cf43c303f3cc0ff003000003c00fc00031
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 14530375587
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f03c8c3d3cf43c300c7fc003f3f000003c00f300331
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 14658375587
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0f0cc3f000cf3d03c830300c7fc003f3f000003c00f300c3d
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 14786375587
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f20fccc3f33f00310003c0003f0c3d
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 14850375587
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f330fccfd3ff40f20ff00310003c0003f0c3d
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 14978375587
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0f20fccc3f03f00310003c00f0f0c3d
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 15106375587
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f3cf433130f40f203f03c0ff03f000003c00f300031
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 15170375587
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0fc8c3d03c83f300c7cfcfff3c3c0003c0003f03f1
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 15234375587
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fcc0f20fc8c3f00c7cfcfff3c3c0003c0003f0c3d
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 15298375587
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f20fcc0310003c0003f0c3d
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 14082383227
noncomputable def c1519tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x61a51761f1d6177da5c49a51761f1d60051a5c85d0005141a60051a5c6985df6970b4977da4485d00050e0b48021a441cb21148d00000002001cb0002021268000e201cb7d148d1868001450
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1d6177e3692d25df8da5a6177e3696980148da401d77d12d2d200e8da5d600523690007d134740011345010002113476175f5d87c49a7d761f1869f5d87c000002140401c02112d
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 143701432444) c1519tll c1519tlr
noncomputable def c1519trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0xd1470285d7d77e1400021470249a7d77e1617545df851cb7d77e15869f5df8549a5177e15d8577d7751cb5177e14b8577d7756a10145dd5d840517756a15df5dd586945df85
noncomputable def c1519trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1d8577dd8f2e15df763da8577dd8f6a1014763c01d134b172e100e763dd84051d8f85d7e38589269f8e16261a7e3858986948e1621cb7e3852926948e16285d523858801c008b17
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30818230602) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 49459566453) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 6 0x5df7d75170147d121100e44d008002000), (unpackWindows 12 2 6 0x7616a12e185d61a49a7586982d21cb007000), c1519t⟩
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tll.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tlr.values = true := by
  decide +kernel
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 143701432444) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519trl.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519trr.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30818230602) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 49459566453) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 14111183247
noncomputable def c1520tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00c3fc303fc03ff03ffc00cf00f3c000000f000fc003f3c0
noncomputable def c1520tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c7ffcc000c7c0313cf33f3ccfc330fcccff330ffcc
noncomputable def c1520tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1520tlll c1520tllr
noncomputable def c1520tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc7f3f103fc7cff100fc7c3f1033c4fcf1ff3c4f3f1
noncomputable def c1520tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f43f3d3fcf7ff3dfc0f40f3df00f4303d3c0f7cf3d
noncomputable def c1520tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1520tlrl c1520tlrr
noncomputable def c1520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1520tll c1520tlr
noncomputable def c1520trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ff4fcfdff3f403fd033f7ccfd0c3f4f0fdfc3f43cfd
noncomputable def c1520trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cbfffd003c8f0f2f3ff43ffd3cff7f3fd03ff4fffd
noncomputable def c1520trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1520trll c1520trlr
noncomputable def c1520trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc3fce3ff3bffce0cf38f3ce03fc8fff2fffcbf3ce
noncomputable def c1520trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc33fffcffc3fffffcfc30ff03cfc3f3f3fcfc3cff
noncomputable def c1520trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1520trrl c1520trrr
noncomputable def c1520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1520trl c1520trr
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c1520t⟩
theorem c1520tlll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlll.values = true := by
  decide +kernel
theorem c1520tllr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tllr.values = true := by
  decide +kernel
theorem c1520tll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1520tlll c1520tllr (by decide +kernel) c1520tlll_closed c1520tllr_closed
theorem c1520tlrl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlrl.values = true := by
  decide +kernel
theorem c1520tlrr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlrr.values = true := by
  decide +kernel
theorem c1520tlr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1520tlrl c1520tlrr (by decide +kernel) c1520tlrl_closed c1520tlrr_closed
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1520tll c1520tlr (by decide +kernel) c1520tll_closed c1520tlr_closed
theorem c1520trll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trll.values = true := by
  decide +kernel
theorem c1520trlr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trlr.values = true := by
  decide +kernel
theorem c1520trl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1520trll c1520trlr (by decide +kernel) c1520trll_closed c1520trlr_closed
theorem c1520trrl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trrl.values = true := by
  decide +kernel
theorem c1520trrr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trrr.values = true := by
  decide +kernel
theorem c1520trr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1520trrl c1520trrr (by decide +kernel) c1520trrl_closed c1520trrr_closed
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1520trl c1520trr (by decide +kernel) c1520trl_closed c1520trr_closed
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 14085583267
noncomputable def c1521tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6ba0045dd30076811774c6ada045dd320b6811774c82da0001081ae800004200000000040007680004086ada00010820e80000420
noncomputable def c1521tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x179de67400022f328100013bcca04000011799d6ba179ddd320e85e7774c01db79ddd31ab6de7774c82db79ddd300000002281
noncomputable def c1521tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2261301425996) c1521tlll c1521tllr
noncomputable def c1521tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe0022ed60b6de779ad6ba179de6b60e85e779ad83a0045e6b4076de779ad6ada045e6b60b681179ad6ba0045e6b5ab6de779ad
noncomputable def c1521tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d5cef3bb574168bceed4003cef3bb53b573bceed4ed5a2f3bb55b560022ed5d058008bb5000e8bceed56d5a2f3bb5
noncomputable def c1521tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383679925) c1521tlrl c1521tlrr
noncomputable def c1521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31810746797) c1521tll c1521tlr
noncomputable def c1521trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x114e08ed74ef3ac15b5d3bceb05d074ef3ac13b5c8bceb056d722f3ac13b5c0022b056d70008ac1741c0022b05d0722f3ac1
noncomputable def c1521trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83a179d56e9ab6de755ba82db79d56e9ae85e755ba6ba004556ea0e801155ba01da04556e9ab681155ba82da04556e8076de755ba
noncomputable def c1521trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98980738) c1521trll c1521trlr
noncomputable def c1521trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe8bcda5d6d74ef385e741d3bce17800380026975b5c8bce179d0722f385e5b5c0022179d07000885e3b5c8bce178ed74ef385e
noncomputable def c1521trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d05cef36d774168bcdb5ced5cef36d75b573bcdb5ced5a2f36d73b560021b5d6d580086d774160021b5d6d5a2f36d7
noncomputable def c1521trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022310039) c1521trrl c1521trrr
noncomputable def c1521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019786332254) c1521trl c1521trr
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994424007605) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dc08bcef345e600200010000), (unpackWindows 13 3 5 0x41d06ba0e8396d71dae82dad5b4076ba0b5b5676ac0038000), c1521t⟩
theorem c1521tlll_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tlll.values = true := by
  decide +kernel
theorem c1521tllr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tllr.values = true := by
  decide +kernel
theorem c1521tll_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2261301425996) c1521tlll c1521tllr (by decide +kernel) c1521tlll_closed c1521tllr_closed
theorem c1521tlrl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tlrl.values = true := by
  decide +kernel
theorem c1521tlrr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tlrr.values = true := by
  decide +kernel
theorem c1521tlr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383679925) c1521tlrl c1521tlrr (by decide +kernel) c1521tlrl_closed c1521tlrr_closed
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31810746797) c1521tll c1521tlr (by decide +kernel) c1521tll_closed c1521tlr_closed
theorem c1521trll_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521trll.values = true := by
  decide +kernel
theorem c1521trlr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521trlr.values = true := by
  decide +kernel
theorem c1521trl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98980738) c1521trll c1521trlr (by decide +kernel) c1521trll_closed c1521trlr_closed
theorem c1521trrl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521trrl.values = true := by
  decide +kernel
theorem c1521trrr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521trrr.values = true := by
  decide +kernel
theorem c1521trr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022310039) c1521trrl c1521trrr (by decide +kernel) c1521trrl_closed c1521trrr_closed
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019786332254) c1521trl c1521trr (by decide +kernel) c1521trl_closed c1521trr_closed
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994424007605) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 14088783267
noncomputable def c1522tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0xf0e8c1894400000020a016ee41217d346ee68c1511c4ee41217d340f0ddb189446ee5db1511c0e34417343c4ee5db1511c9e7c0000400000000004009e5400004000e3400010084ee68c1511c
noncomputable def c1522tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x7d3c002427d72a10cd56890e350bb7a697d3c0024255001ddb15e61353c002427d00018d13a4100020d13a4134b000026217cb0000160900004171e1d001c0082e35353c0024255
noncomputable def c1522tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 193923585) c1522tlll c1522tllr
noncomputable def c1522tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x4ee58d14ac96ee58d14ac972ca8c1a2bd86c9db1a2bd00428c1a2bd86ca8c1a2bd0041db1a2bd4f2a0d182956f2a0d182956f298d182950f298d182954f298d182950f2a0d1829572c9db1a2bd
noncomputable def c1522tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x87118c7572172a20c757216ee50bb6af90e610bb62f54ee50bb6af972a18c757216f290bb62d550881219aed0f0e0d14ac94ee60d14ac96ee60d14ac94f290bb62d588881219aed
noncomputable def c1522tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1034429745865) c1522tlrl c1522tlrr
noncomputable def c1522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9281706219145) c1522tll c1522tlr
noncomputable def c1522trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 14 0x7850e02000289d0e0289228c18f458921db18f4551228c18f4500001050e0272f8121773d72de8c15f291a68121773d001e8c15f29869ddb15f2972dddb15f29869e8c15f295121db18f45
noncomputable def c1522trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x1a680139eb272a10bb44c66ee66ab6ea26ee63ab6ea24ee66ab6ea272f800b9eb20f0d8af649e0f0e0af649e1a68008585e00020af201e001ddbd303672f800258864ee63ab6ea2
noncomputable def c1522trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 414130206) c1522trll c1522trlr
noncomputable def c1522trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x87120d19106001e8a5950e87118d1910672dddb594e672a18d1910672a20d19106869e8a594e672de8a594e64ee60af64de4ee58af64de6ee58af64de6ee60af64de869ddb594e6
noncomputable def c1522trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x869d0cd72af72dd0cd72af869e0c772af869d8c772af72dd8c772af72de0c772af353c0003e4f001d8d18677001cb8f1a170f0e6ab4f12001c0021a177d3c0002a2f001e0d18677
noncomputable def c1522trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1034611805970) c1522trrl c1522trrr
noncomputable def c1522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9281705034950) c1522trl c1522trr
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9281974261537) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 7 0x83458d143360c7631e8c142eddb104844172e3c0080008000), (unpackWindows 14 2 7 0x7d3cd4f87103c372f9bb94ee5cb772a21a71a6838d001c000), c1522t⟩
theorem c1522tlll_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tlll.values = true := by
  decide +kernel
theorem c1522tllr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tllr.values = true := by
  decide +kernel
theorem c1522tll_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 193923585) c1522tlll c1522tllr (by decide +kernel) c1522tlll_closed c1522tllr_closed
theorem c1522tlrl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tlrl.values = true := by
  decide +kernel
theorem c1522tlrr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tlrr.values = true := by
  decide +kernel
theorem c1522tlr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1034429745865) c1522tlrl c1522tlrr (by decide +kernel) c1522tlrl_closed c1522tlrr_closed
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9281706219145) c1522tll c1522tlr (by decide +kernel) c1522tll_closed c1522tlr_closed
theorem c1522trll_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522trll.values = true := by
  decide +kernel
theorem c1522trlr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522trlr.values = true := by
  decide +kernel
theorem c1522trl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 414130206) c1522trll c1522trlr (by decide +kernel) c1522trll_closed c1522trlr_closed
theorem c1522trrl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522trrl.values = true := by
  decide +kernel
theorem c1522trrr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522trrr.values = true := by
  decide +kernel
theorem c1522trr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1034611805970) c1522trrl c1522trrr (by decide +kernel) c1522trrl_closed c1522trrr_closed
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9281705034950) c1522trl c1522trr (by decide +kernel) c1522trl_closed c1522trr_closed
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9281974261537) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 14101583267
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc33ff003c80ff2f003803f10c0f4f0cc00000f000000c400fd
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 14104783267
noncomputable def c1524tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x75da8a65d30076811974c75da0465d30076a29974c75da0452901d76a294a4000000000400076800040875da0022901d76d294a40
noncomputable def c1524tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11999d00000008a0400023332810000bd4ca04076cd7a74c75db4a65d30076c17a74c75db05e9d31d76cd7a74c
noncomputable def c1524tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31896213324) c1524tlll c1524tllr
noncomputable def c1524tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d76a2905b901da04416e5d7681105b901da8a416e5aeba294cb5000135ea6740038008cb56bae04532d5aebd294cb5
noncomputable def c1524tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed752999dd3b5c8a66776ed722999dd3b5d4a66774076af535b975db4a416e4076d3335b975db4ccd6e5d76af535b9
noncomputable def c1524tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31896176057) c1524tlrl c1524tlrr
noncomputable def c1524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68659613) c1524tll c1524tlr
noncomputable def c1524trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6baf482f4d8003a20bd366bae882f4d8003d20bd3600000114e080006665382bb5d05ea774ed74d7a9ddbb5d35ea7740006a65382
noncomputable def c1524trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed722948663b5c045219aed701148663b5c8a52198ed700088666baf99af4d8003ea6bd366bafa9af4daed70008866
noncomputable def c1524trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046920502) c1524trll c1524trlr
noncomputable def c1524trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ed76a6bbea3b5d99aefaaed7666bbea3b5da9aefa8ed7520bbeabb5d4a52198ed7220bbeabb5c882efaaed7520bbea
noncomputable def c1524trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aebaf536af6baf4a41abdaeba3336af6baf4ccdabdaeb81106af000e8ccda5c003d333697000ebd4da5daeba2906af
noncomputable def c1524trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533975) c1524trrl c1524trrr
noncomputable def c1524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019872888934) c1524trl c1524trr
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019854957021) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x4d7a82f54a6514c8119a5288a5008a2f53a6668cce94822900221a9af335d20b441600200010000), (unpackWindows 7 3 5 0xd75eed71dae75da03b40038000), c1524t⟩
theorem c1524tlll_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tlll.values = true := by
  decide +kernel
theorem c1524tllr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tllr.values = true := by
  decide +kernel
theorem c1524tll_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31896213324) c1524tlll c1524tllr (by decide +kernel) c1524tlll_closed c1524tllr_closed
theorem c1524tlrl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tlrl.values = true := by
  decide +kernel
theorem c1524tlrr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tlrr.values = true := by
  decide +kernel
theorem c1524tlr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31896176057) c1524tlrl c1524tlrr (by decide +kernel) c1524tlrl_closed c1524tlrr_closed
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68659613) c1524tll c1524tlr (by decide +kernel) c1524tll_closed c1524tlr_closed
theorem c1524trll_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524trll.values = true := by
  decide +kernel
theorem c1524trlr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524trlr.values = true := by
  decide +kernel
theorem c1524trl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046920502) c1524trll c1524trlr (by decide +kernel) c1524trll_closed c1524trlr_closed
theorem c1524trrl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524trrl.values = true := by
  decide +kernel
theorem c1524trrr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524trrr.values = true := by
  decide +kernel
theorem c1524trr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533975) c1524trrl c1524trrr (by decide +kernel) c1524trrl_closed c1524trrr_closed
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019872888934) c1524trl c1524trr (by decide +kernel) c1524trl_closed c1524trr_closed
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019854957021) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 14117583267
noncomputable def c1525t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffc33fe0c0fc0ff2003f400f2f00fbc03d3c3c403f13c3300000cc000f000000c4303d
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1525t⟩
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  decide +kernel
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 14120783267
noncomputable def c1526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc40031cc0c4f3cc00000f0003c330ffcc
noncomputable def c1526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff7c0fdcc3f7303d03fc4fff10c0f400fd
noncomputable def c1526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1526tll c1526tlr
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc303f0cfffcffef03fbc3fe0fff80ff23fff400f20fff4f3fd03ff7cffdcfff7c03e
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1526t⟩
theorem c1526tll_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tll.values = true := by
  decide +kernel
theorem c1526tlr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tlr.values = true := by
  decide +kernel
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1526tll c1526tlr (by decide +kernel) c1526tll_closed c1526tlr_closed
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 14133583267
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d3f330003100fc4fcc000000f0003c300f0cc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfffc33e0c0fc0ff2003f40cfd003cbc03e
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 14136783267
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc4303d00fc4f3f103fc4ffcc000c4f0cc00000f0003cf30f0f1
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3ffff3ff83ffe0c0ffc0fef0ff80ff203ff400f2f00f833fe
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 14139983267
noncomputable def c1529tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22f328100013bcca06abade7774c01db79ddd31abade7774c00000008a04076811774c6aea045dd31aba8000420000000004000768000408aaea0001082aba811774c
noncomputable def c1529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b560022f557558008bd5000e0022ed4003a2f3bb5000f3bceed4076de779ad6aeb79de6b5aba81179ad000179de67407681179adaaea045e6b6abade779ad
noncomputable def c1529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1145245) c1529tll c1529tlr
noncomputable def c1529trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed700088de5d5c0022379abade715baaaea04456e8076de715baaaeb79c56e80005e6538201da04456e9755cef3bd55d568bcef54ed5cef3bd500000114e09aba81115ba
noncomputable def c1529trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b573bceb1d755cef3ac75d560022b1ced5a2f3ac75d568bceb1c003a2f3697000f3bcda5d7574ef38de5d5c8bce378ed74ef38de000e0009a5ced58008ac7
noncomputable def c1529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019822946526) c1529trl c1529trr
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019420294101) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dc08bcef345e600200010000), (unpackWindows 7 3 5 0x155d5aba80ed5d5676ac0038000), c1529t⟩
theorem c1529tll_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tll.values = true := by
  decide +kernel
theorem c1529tlr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tlr.values = true := by
  decide +kernel
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1145245) c1529tll c1529tlr (by decide +kernel) c1529tll_closed c1529tlr_closed
theorem c1529trl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trl.values = true := by
  decide +kernel
theorem c1529trr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trr.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019822946526) c1529trl c1529trr (by decide +kernel) c1529trl_closed c1529trr_closed
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019420294101) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 14117583287
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfffc03f0c0fc0ff2003f400f20cffbc03d3c3c403f13c3300000cc000f000000c4303d
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
