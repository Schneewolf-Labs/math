import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c1210M : Machine 4 := unpackMachine4 2671708817
noncomputable def c1210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4c3100c3030c0c7c31
noncomputable def c1210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb03203cb3cd3037c0dc334032
noncomputable def c1210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1210tll c1210tlr
noncomputable def c1210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff803e03f8ff2f3c83f2cfcbff2
noncomputable def c1210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cc0f3ffbffe300cccf
noncomputable def c1210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1210trl c1210trr
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1210t⟩
theorem c1210tll_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tll.values = true := by
  decide +kernel
theorem c1210tlr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tlr.values = true := by
  decide +kernel
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1210tll c1210tlr (by decide +kernel) c1210tll_closed c1210tlr_closed
theorem c1210trl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210trl.values = true := by
  decide +kernel
theorem c1210trr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210trr.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1210trl c1210trr (by decide +kernel) c1210trl_closed c1210trr_closed
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 3311708817
noncomputable def c1211tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03c70f1c034c3100c3c30c0c7c31
noncomputable def c1211tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3c80323337ccdcf37032
noncomputable def c1211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1211tll c1211tlr
noncomputable def c1211trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffb03e03fbff20fcb3f23fc803e
noncomputable def c1211trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cc0f3ffbffe30ccccf
noncomputable def c1211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1211trl c1211trr
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1211t⟩
theorem c1211tll_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tll.values = true := by
  decide +kernel
theorem c1211tlr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tlr.values = true := by
  decide +kernel
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1211tll c1211tlr (by decide +kernel) c1211tll_closed c1211tlr_closed
theorem c1211trl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211trl.values = true := by
  decide +kernel
theorem c1211trr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211trr.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1211trl c1211trr (by decide +kernel) c1211trl_closed c1211trr_closed
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 3951708817
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f3c4c0df0370f100c303003c4cf1
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c03333f3fef3cb03e0ff8ffe
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 4591708817
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33333c3fe33cb03ecff8c0d33340f100c3c30c3c7032
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 5231708817
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f333c3fecff8003303703200c00f1c3c4cf2
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 5551708817
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f3c4c0df0370f100c303003c4cf1
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cffef3c83fecffbffe
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 5871708817
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30340cdc3340f100c0c30f0c30f1
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00ccc33c03c3fe33c803ec0fb3fe
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 7727708857
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf20ff8c0d00c030c03c7032
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 7727708937
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3fc8cf2cfc83feccc8f0dc0c80f100c030c30370f2
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 7727708957
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2af600028740029ed872d00007b60a0400036d8281000a00010340559fb6c440157dedb11005580f6c440000000060000000f6c44000166db1100000003281
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17ba0000382000003ce25800280f65e1000b66d978405400003820156001f7640559ecddd92af603da8d4abd9fb6a352af7deda8d4055f6cddd9
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795707181) c1219tll c1219tlr
noncomputable def c1219trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5ee9def7b6805700f66e25ee8001fb697ba00fdeda5ee87ef7b68abd80fd9d22af67ef6748002f6cd9ba000a001e6880029ecd9ba2af6001e748abdf7bd9d2
noncomputable def c1219trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab89fbdb4f2ae3def6d3c0089ecdb4f0023db36d3cab880fdb4f0157dece3b80088007b4f015dded9b8805580f38ee01567ece3b8ab88007b4f
noncomputable def c1219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23387137762) c1219trl c1219trr
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94058646) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1def4fde80fdef6c7edacdb00f6ed9a7b340038000), (unpackWindows 4 3 5 0x2af602ac0028000), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795707181) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219trl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219trl.values = true := by
  decide +kernel
theorem c1219trr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219trr.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23387137762) c1219trl c1219trr (by decide +kernel) c1219trl_closed c1219trr_closed
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94058646) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 7727708977
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8032c0c8c0d00c030c03c4f0d
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3fe333f3f2c3c8cf20fc8ff2
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 7727709057
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf1f3c7f3c00c033c3cf00f1
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333c3fec0c8cf2f3c8ffe
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 7727709157
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3fc8cf2cfc83feccc8f0dc0c80f100c033c30370f2
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 11631708817
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333c3fecfc8ff2000f0f2c0cb33230340300cc00f13c34cf2
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 11951708817
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf0ffb3f23fc8003c3cb032ccc8c0d00c00f13c34cf2
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 14127708837
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe33cbcf23ffbc0df3c4c0d03c4030c0c3c0c33c7032
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 14127708857
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c4c3100c3c0cc0c7c31
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33ff3fe33cbcf20ff8ffe
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 14127708877
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffb03233c80f100c3c0c3037cf2
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 14127708937
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff03233c83fef0300f100c000c3030c0d
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 14127708957
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf20ff8c0d00c3c0c03c7032
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 14127709057
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcffef3c83fefff8c0dc0cbc3100c3c3c03c4cf2
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 14127709137
noncomputable def c1231tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x521b3617cf0014800d85f3c00520d3617cf083d101b34d3420f44d34d34d083d16cd34d3420f44001b34d083d100034d3400049b3617cb083d100000d3400014d85f5c8000000000030000001b85f0c00055d00001b1c00048d3617cb083d100d34d34
noncomputable def c1231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x122d134d34d8448b44000d361122d100d34d8420f44000035b000003617d7480000006e17d5000150006e1740122c06cd8510048b6cd361441483db34d8510048b34d361440122c034d8510520f00d361441483cd34d8510520f01b36144
noncomputable def c1231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90224378208580) c1231tll c1231tlr
noncomputable def c1231trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x123617cb5e0000001d9545800050001d92200015b85f2174000085f5d21500014d85f217401480000070200014d85f2034000085f5c501000140000203400000000c50148b4406cd361122d10006cd840000217c3140400056e17c80d
noncomputable def c1231trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x520f0006d1871483db34d461c520f01b351871483c034d461c048b01b8517f1483c000d461c520f34d351870122cd36145fc00150001dd670122c036145fc01486cd84f7e0052003613df8014834d84f7e0052006e13df8048b6cd8517f
noncomputable def c1231tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 79156464478) c1231trl c1231trr
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 319757846007172) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x1b85b36134d8403616e17cd85f0006c06cd6cd34d34d00d34000d0001c0000), (unpackWindows 7 3 6 0x1500048520f0122c0148000140000), c1231t⟩
theorem c1231tll_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tll.values = true := by
  decide +kernel
theorem c1231tlr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tlr.values = true := by
  decide +kernel
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90224378208580) c1231tll c1231tlr (by decide +kernel) c1231tll_closed c1231tlr_closed
theorem c1231trl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trl.values = true := by
  decide +kernel
theorem c1231trr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231trr.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 79156464478) c1231trl c1231trr (by decide +kernel) c1231trl_closed c1231trr_closed
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 319757846007172) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 14127709197
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccf20ff8c0d00c3c3c03c7032
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 15407708817
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffb03233c8c0d00c00f1f037cf2
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 16751708817
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8c0df034cf100c303003c7cf1
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fcffef3cbc3e0ffbffe
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 17391708817
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbccdc0c8cf2c3c4c0d00c3c3003c4ccd
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cfc3333fcffef0f83fecffbffe
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 18031708817
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8c0df034cf100c303003c7cf1
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3c83fe3ffbc03
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 18671708817
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbccdc0c8cf2c3c4c0d00c3c3003c4ccd
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ffffe0ffb3fe3ff8c33
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 20527708837
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ff03233c83fe0f300f100c000c0330c0d
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 20527708937
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0ff8cffcfcb0f233c8ff2c0c8c0d3c343cc00c033003c7332
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 20527708977
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb0320cc8c0d00c03cc03c4f0d
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3fe33ff3f2c3c8cf20fc8ff2
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 20527709137
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf340fcd03fc4cffc003c4300d30ff0c0fc00ff00ff0000c033f00ffc00ffc
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff0cffc30ffcc3ff33ff33ff8c3fe03ff8c0fe300c830f200ffb303f
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 21871708817
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f340cdc3373cd3034cf1f3c40f100c3030c3c7c0d
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc033ffbffe30ff0fe0ff803e33cbcf203fb3fe
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 22511708817
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cd33343cdc3c4c0d00c3c3003c40cd
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcffcff8c3330fc0fe33c803ec0f83fe
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 24751708817
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3fecfc8ff20f0f0f2c0cb33230340300cc00f13c34cf2
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 54108817
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343f13034ff000c0cf00fc00f1
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb0fe0ffb03e3f3703233c80fe
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 127708837
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f03233c83fe0f300f100c000c0330c0d
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 127708857
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c03fe0030c30f200334c032000f800f13c0c7f031000c400300003003cc0c0c4300d
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 127708877
noncomputable def c1248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fe030c03e33c83f203fb03230340320f3003000300cc03c40f2
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  decide +kernel
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 127708937
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33fc83fe33cb332c3cb3f23c340f130340cc00c03300f33032
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 127708957
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc40f31003c4f031000c3c00c00f33f031
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0cf0c3fc30fc03e3c334c0320c3c803fe
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 127708977
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8f0dc0c80f100c00cc0f30c0d
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cff20ff83f203cb0f233cb3f2
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 127709037
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0334300d0033400f100ff303fcc03c4f03cc00f3c03cfc0c000300c0c33030000f030fc
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfc303f0f0fc3f030c00c3c030cf0c300ffb003ef00f830f23c334c032000fb03fe
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 127709057
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc337f031003c4300d30ff33031000c0c03c00ff0f031
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f30c303f0c3fc300ff8c3fe0c3cb30f2300f830c3
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 127709137
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c0d0ff33fc03c703c03f03f000c0cf03fc30fc
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc30ffb3fe330f03e03fb0320f34fcd33cb0fe
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 127709177
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccf20fc83fe03c4c0d00c00fc0ff3032
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 127709197
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0c8cf20ff80f100c00fc0ff0c0d
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 191708817
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fe030c03e33c83f203fb0320f34032303403003c400d03340f2
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 255708817
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb03200c00f13034cf2
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 7999708817
noncomputable def c1259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0c0cf3fc8cf2cfc83feccc8f0dc0c80f100c033030370f2
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  decide +kernel
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 20799708817
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8cf233343cd3f340f10fc43f000c0cf03fc0c0d
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fccc30f0c3fe03fb0fecff8fc3
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 447708817
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0f0f3f2c3c8cf23fc8f0dc0c80f100c03303037332
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 511708817
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c830f23ff34f0cd3cf34c0320cc343ff10c03400f1000c00f310cfc43f0d
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc33ff0cf0c303ffbcffe3cf0fc0fe00ff83ff20cfc8cff2f00fbc3fe
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 575708817
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33fc83fe0fcb0f233cb3f2cccb0320cc8c0d00c00f13c340f2
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 639708817
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c30ffb3f23fc8003c3cb032ccc8c0d00c00f13c34cf2
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 767708837
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0320c3cb00f1fcf3000f10c03433ccccf30c0cc000c3000cf0330f3cc
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccc3fe00ffb03fef0ff8cff3
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 767708857
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cdf033400f13c0c7f0310c037f3cc300c433cc000c3300c3cf333031
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff3f03cc0ff3cffccc3fef0ffb003e0c3cb30f200ff8c0f3
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 767708937
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33fc83fe33cb332c3cb3f23c340f13034ccc00c030c3f33032
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 767708957
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83f303c8cf20fc8c0d0c34fcc00c0ccc03c7032
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 767708977
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203c4c0d3c34ccc00c0c0c3c30fcc
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cf83fe03ccff2c3c8cf2cfc803e
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 767709037
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf0f3fc3cfc03e300c830f200ff8f0cd003c4300d3c3f00030fc0c3f03c0cff3f0cd
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 767709057
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cc0ff300ff830f2f00f8f0f33c33400f10c03433fc000c3f03cfc0c4c032
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 2) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 767709137
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13034ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf3fe33cc3f3c0fb0fe3f3703233c83fe
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 767709157
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcf03233c80fe03c4c0d00c0cfc3ff03cd
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 767709177
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0c8cf20ff80f100c0cfc3ff0c0d
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 8575708817
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe0fcccfecfc8ff20ffb0f2c0cb33230340300cc00f13c34cf2
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 1087708837
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c43f130340cc00c03f000303cc
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fec0c8cf2c0f83fe
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 1087708857
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdc0c80cd33343cd03c43f100c03f00f30c0d
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0f333cc3f3c3f83fe00fb03e03fb3fe
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 1087708877
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323034ccd3f340f100c03f00f303f1
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fec0f80fec3fb3fe
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 1087708937
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cb3323c34ccd3f340f10fc43f000c03300f30c0d
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33fcc3fecff8cf3c0fb33e33cb3f23fcb0fe
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 1087708957
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc40f31003c40fcc000c00ff00cf303fcc
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff34f3cd0ff34f0cd0ffc4300d03c3433cd
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ffbc0fe00ffbc03e0c3c803f203fc8c0fe
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcc0ff30ffcc33f333ffbcffe3c3ccf3f3
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 1087708977
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333203cb0323334fcd0cc83f130343cc00c03f003c4f0d
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30ffb3fe33cf03eccfb3f233c83f23fcb0fe
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 1087708997
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cb3323c34ccd3f340f10fc43f000c00f00f30c0d
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff3cff833333cf33ec3f8ff233cb3f2c0f83fe
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 1087709037
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03400f103fc4fffc03ff03ffcffff0f3fcfc3f033fcfc0f00030fc0c00ff03c3f3f3fc
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff33c3ccc3fe33ffbf0f3303f830f2f00f83fcdfc33433cd300c803fe
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 1087709057
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34c0d33340f100c03f00ff03f1
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe33cb03ec3fb3fe
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 1087709137
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34c0d33340f100c03f00ff03f1
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe33cb03ec3fb3fe
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 1087709157
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34c0d33340f100c03f00ff03f1
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe33cb03ec3fb3fe
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 1087709177
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323034ccd3f340f100c03f00ff03f1
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe0fcb03ec3fb3fe
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 1087709197
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34c0d33340f100c03f00ff03f1
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe33cb03ec3fb3fe
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 1151708817
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c83cd3f34c0d00c00f10fc4ccd
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fec0f80fec3fb3fe
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 1215708817
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3f20ffb03200c00f13034cf2
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 1279708817
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f333c83fe303403003c7032
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 92668937
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc300cb03200380f1303400c00c0c30c0300cd
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 124668937
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340ccc3300f13cc300c00c0c300cc330c
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c33e330c3c303cb0f20337032ccc803e
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 7747068977
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cf3230cb332c3c8f0d03c4c0dcc300300cc300cc333032
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 9027068977
noncomputable def c1295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc40ccc33030c00c000cc03330c
noncomputable def c1295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbf0d00c830d33c4c0df034f0d
noncomputable def c1295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1295tll c1295tlr
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cfc3f30c3c3ff0c0c303cb0f23ccbc320ccb332fcc8cc3
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1295t⟩
theorem c1295tll_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tll.values = true := by
  decide +kernel
theorem c1295tlr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tlr.values = true := by
  decide +kernel
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1295tll c1295tlr (by decide +kernel) c1295tll_closed c1295tlr_closed
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 10307068977
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f13034f0d0c3330c00c000cc0330cc
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf030ccc33f0cf3230c8332cccb0f2
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 23107068977
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0d00c80f10f333cc303730c033300c00c000c0c330cc
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c0ff030ccc30f0f0f20fcb33230c83323ccb3f2
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 92669037
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3c0cb0cd00c800e30340f1c3c403c00c0c30c0f00cd
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 9027069077
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1fcc40f1c3c733100c303c0cc4f31
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33fcc3033cc323037c0dc0c8cc3
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 10307069077
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc8c032cc0c8033203cf000f1000c0c03c00cf0300d
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc0cf0333c03cf0ffc830c30c3c83cf20cfc80cc3
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 5187069177
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c003330c00f303703200c303c03c4cf2
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 7747069177
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dcff00f1303733c00c0330c0f30fc
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0f3f2cccb0f233c8ff2
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 10307069177
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dc0c80f10ff33fc303733c03f303c00c003c0cf30fc
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c3cf030ccc30f0c3f2cfcb0f2ccc80f233c8ff2
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 17987069177
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c0df03703203c4cf100c3030c0f3cf1
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff00ccc3f30ccff
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 23107069177
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3ff33c83f2330c0f130340fc00c303c0ff3032
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 7900668817
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0f30ec3cb00ec33b332c0c8c3230340300cc00f13c34f32
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 20700668817
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccd3f370320fc4c0d00c03f003c4f0d
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3ce330cfc3c03b30e3ccb0f2cfcb0ce
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 7932668817
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0cb332c3c8c0d00c033003c4f0d
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0f0fe3fcb03eccfb3fe
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 20732668817
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcff8cc3c0f8cf23fcb0fe3f34c0d33340f100c03f00fc7032
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 7964668817
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f00380c3330c0cd00c80f100c0c303037032
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 7980668817
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32c3c8c320337032ccc80f1303433000c0c303cc0f0d
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33ccc33f0c03ecfc8ff20cfb00f
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 7996668817
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8f0d03370323cc00f100c0c300cc0c0d
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f00fcc3c0cf330c3c3c3c803e0cf8fc3
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 10499068817
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb3323c3403200c00f13037032
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0c3f30f033c00f030ccc33f0f00f
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 14364668817
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330c03f030f032003b0c3c334c0d03340f100c0c30c3c4032
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 14390268817
noncomputable def c1315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3cf00fc30f000c0c3003c0cf0
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034ff1ffc43f1ffc00f1c3c73f1
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c1315tll c1315tlr
noncomputable def c1315trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8fcdff343cdc334ccdf3373cd
noncomputable def c1315trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc3f30c3fec0f80fec3fb3fe
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1315t⟩
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tll.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tlr.values = true := by
  decide +kernel
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trl.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trr.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 20764668817
noncomputable def c1316tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10fc43f000c00f033c0ff0
noncomputable def c1316tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccb03233343cd3f34c32
noncomputable def c1316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1316tll c1316tlr
noncomputable def c1316trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c3cecf380cecfcb00ecc3b0ce
noncomputable def c1316trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffc0ffc3fc33f3f0c03fc0ff33f
noncomputable def c1316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1316trl c1316trr
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316tll_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tll.values = true := by
  decide +kernel
theorem c1316tlr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tlr.values = true := by
  decide +kernel
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1316tll c1316tlr (by decide +kernel) c1316tll_closed c1316tlr_closed
theorem c1316trl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316trl.values = true := by
  decide +kernel
theorem c1316trr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316trr.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1316trl c1316trr (by decide +kernel) c1316trl_closed c1316trr_closed
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 20796668817
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303233c8ccd0f34fcd03c43f100c0cf00fc0c0d
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccc30f0f03fc3f83fe3fcb03e03fb3fe
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 23299068817
noncomputable def c1318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccc30f0f03fc0c8cf200c00f130343f2
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  decide +kernel
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 399868837
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1fc300f1c3c430ccc300f000c3030c3c0f0c
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3c0cb00e000fc0d3337ff1cfc4ff13037ccd
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 431868837
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330f03e300cccdcfc4c0dc0cb0f1cc300f1c03003003c000c0c303f1
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 387068857
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c8cc303c40300c30c0d
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 387068877
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3330c3c30fc80f2c3cb3f2c0c8c0d3c3430c00c033003c7332
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 387068897
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3030f0f2cfc8cc3c0c8c0d3c3430c00c033003c7332
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 387068937
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f332c3cb3f23034f0d00c030c03c7032
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 387068957
noncomputable def c1325tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x364e28101579cc9d70000000328100007938a0405580f275c0000000060000000f2714000126c9c500559f3275c
noncomputable def c1325tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb26c96e4abbe732a35000a03c96e4abb80f2a352aee00028740029e4e82d000b993a0b4abb9f32a35
noncomputable def c1325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089677) c1325tll c1325tlr
noncomputable def c1325trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x177a00f9cca01607cc9ae805867326ba5de8001f32977a000038201567936f24055e64dbc901500000e0805800f26ba
noncomputable def c1325trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aef9ce654cabb80f99532aee7ce654c002e64d9435de99ce73280028007923000a793650cabb8007953
noncomputable def c1325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613329833162) c1325trl c1325trr
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951263177) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce4f9c80f9ce647cca4d900f2cc9a79340038000), (unpackWindows 4 3 5 0x2aee02ac0028000), c1325t⟩
theorem c1325tll_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tll.values = true := by
  decide +kernel
theorem c1325tlr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tlr.values = true := by
  decide +kernel
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089677) c1325tll c1325tlr (by decide +kernel) c1325tll_closed c1325tlr_closed
theorem c1325trl_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trl.values = true := by
  decide +kernel
theorem c1325trr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325trr.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613329833162) c1325trl c1325trr (by decide +kernel) c1325trl_closed c1325trr_closed
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 2) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951263177) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 387068977
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3cfcb332c3c80c300c8c0d3c3430c00c033003c7032
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 387068997
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c3cb3f2000cf0dc0c80f100c030c3037332
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 412669037
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c4c0d3c34ff000c033033c033c
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30f380c3330f3f20ccb332c3c80ce
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 444669037
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c4c0d3c34ff000c033033c033c
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30ff8cc30f0f3f2cccb0f20fc80fe
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 387069057
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33037c0dc0c80f133c4f3c00c033cfcf3cf1
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 5507069077
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c003330c00f303703200c033c03c4cf2
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 8067069077
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc3cfcb0f233c8ff2c0c8c0d3c3433c00c033003c7332
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 10627069077
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8f0dc0c80f100c03300cf0c0d
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cff2c3c8cf2cfc80c3
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 11907069077
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc33fc8cf2cfc8303ccc8f0dc0c80f100c033c30370f2
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 18307069077
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f130370320cf0f3c00c0c3cf0f3f3c
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff30fc3ff3cbc03330ccff
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 23427069077
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8f0dc0c80f100c03300cf0c0d
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c33f0cff233c83f2cfc8cc3
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 24707069077
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c33f0cff233cb3f2330f3323c3703203c40300cc033c30370f2
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 387069097
noncomputable def c1338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c8cc303c40300cf0c0d
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1338t⟩
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  decide +kernel
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 387069157
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f332c3cb3f23034f0d00c033c03c7032
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 387069177
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3cfc80f2c3c8cc3c0c8c0d3c3433c00c033003c7332
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 387069197
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0f3f2cccb0f2030cc0d3c3433c00c033003c7032
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 454268817
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300dcc037c0f10cfc7f3f13fcc7ff31000c3003003cc400f1
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f0f0fc00e0c30f30c3300c800f2f0c34f0cdfc33700f2
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 463868817
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc4300dffcc400f10cfc7f03103cc73031000c3c0313c0c4ff31
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc3c3c000c30c3cc30c00f2c03cbf0cdf0c34f0cd300cbc00e
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 2) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 486268817
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c34300d00c3733f1c03c433f1fcfc7ff31f3cc4ff3103cc400300c0c33030c3cc400f1
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f0c03c3c0f0c30c3c00fbc03ecc30f00f2300c800f23c33400cdc0337c0cdfc334003e
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 2) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 518268817
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e330f00e33370320c383f1cfc40f100c00f0c3c4c0d
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 521468817
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc38cc3303403003c7032
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 524668817
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ccc30f0c30e0fcb3f2030c0f20ccb3323c3403003c4c0dc0cb0f2
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 527868817
noncomputable def c1348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3030f3f20c38cc3cccb0320cc8c0d00c00f13c370f2
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  decide +kernel
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 534268817
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0f2cfc830e3c3703200c00f13037332
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 537468817
noncomputable def c1350tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7c3100c003130c4f31
noncomputable def c1350tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcbccdff34f0d0034c0df037f0d
noncomputable def c1350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1350tll c1350tlr
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0fcc33f0c0c3c33b3ce330cf0e0c3b30ecfc8332cccb0f2c03bf0e
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1350t⟩
theorem c1350tll_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tll.values = true := by
  decide +kernel
theorem c1350tlr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tlr.values = true := by
  decide +kernel
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1350tll c1350tlr (by decide +kernel) c1350tll_closed c1350tlr_closed
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 540668817
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30c3b0f2cfc80c30cc8032c0c8c0d00c00f13c37332
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 543868817
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3030ccc30c3b0f2cfc80030cc8032c0c8c0d00c00f13c37332
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 550268837
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0343cd33c7cf13034c0c03c4cf000c3030f3c30f1
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3e03fb0fe0cfb33e3f37fcdc0c8f3e
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 550268857
noncomputable def c1354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d0f37c3103c70f1303303100c0cf0f3c0c31
noncomputable def c1354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3e03fb0fe0cfb33e3f37fcdc0c8f3e
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  decide +kernel
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 550268877
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f0320cf80fe03c4c0d00c0cf030303cd
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 550268937
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe330c3cdc0c833e30300f100c0cf00030c0d
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 550268957
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf340320c3400d3034f0d3f30f0c3330ff000c0cf030300f1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0c0c303f83fe330c3f2cfc80f20ccb332c3c833e
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 550268977
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe330c03e0f370320cf80f13034cf000c0c3030300cd
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 550269037
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f130340cd33c0c3c00c0c30f0c00f1
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cfb33e03f803e0f373cdc0cb03e
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 550269057
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370f130343cd30f3c3100c0cf0f3c00f1
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c0fec3f8cc3ccf8f3eff370320cfbf3e
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 550269097
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33370f130340cd33c0c3c00c0c30f0c00f1
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f33e03fbc03c0f8c3ecf3703200f833e
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 550269137
noncomputable def c1362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ff0ffc0c3cf3c03f000c0c3033c33f0
noncomputable def c1362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff13ff00f133f03fccff30f1
noncomputable def c1362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1362tll c1362tlr
noncomputable def c1362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8fcdff37032f3343cd03370cd33373cd
noncomputable def c1362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30c3fecff8cc3fcf80fe0cfb33e3cfb0fe
noncomputable def c1362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1362trl c1362trr
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1362t⟩
theorem c1362tll_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tll.values = true := by
  decide +kernel
theorem c1362tlr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tlr.values = true := by
  decide +kernel
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1362tll c1362tlr (by decide +kernel) c1362tll_closed c1362tlr_closed
theorem c1362trl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362trl.values = true := by
  decide +kernel
theorem c1362trr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362trr.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1362trl c1362trr (by decide +kernel) c1362trl_closed c1362trr_closed
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 550269157
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe330c03e0f370320cf80f13034cf000c0c3030f00cd
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 550269177
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f0320cf80fe03c4c0d00c0cf030f03cd
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 553468817
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc30cf8f3efcf8c0df034cf100c00f1f3c7032
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 8236668817
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cfc33fc8cf2cfc833eccc8f0dc0c80f100c033030370f2
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 559868817
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xcf8cc3303403003c7032
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 566268817
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd3034f0d3334ff003c4cf000c00f00fc03f1
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3c3f83fecff833eccfb3f2cccb0f2c0f80fe
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 569468817
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f0f2cfc833e3c3703200c00f13037332
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 572668817
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3330c3c30cfb0f2cfc80c3cccb0320cc8c0d00c00f13c340f2
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 575868817
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c33ec3cb3f2030f0320cc8c0d00c00f13c37332
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 1862268817
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3f00e3337032330c3f1cfc40f100c00f0c3c4c0d
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 1871868817
noncomputable def c1373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cfc4c0d33370f100c00f003c43f1
noncomputable def c1373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3ccc3000f003300c00f
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1373t⟩
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  decide +kernel
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 1894268817
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30343f1cfc40f100c0c3003c30f1
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3ccc30c3c03ec334ccdc0cb03e
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 1903868817
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3ccc3c0f8c03003cccdcfc4c0dc3c403003c00f10fc7032
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 3139068817
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x330c30f303403003c7032
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 8259068817
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc30c3f0f2cfc8cc33c3703200c00f13037332
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
