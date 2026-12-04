import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def c1077M : Machine 4 := unpackMachine4 1087388977
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff00f30cf000c00f00fc00f1
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcf3fec3f83fe33cf03eccfb0f20ccb332cfc80fe
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1087388997
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f34f0d0fc4c0d3334ff00f30cf000c00f00fc00f1
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33fcc3330ffb3fe33cf33e03fb3f2cccb0f2c0fb0fe
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 1087389177
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34c0d33343cd0ff00f100c0cf00fc03f1
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fe0fcb03e03f83fe
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 1087389197
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0fc4c0d33343fc00c0cf00fc00f1
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fec0cb03e03f83fe
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 1215388817
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3034ccd0f340f100c0cf00fc03f1
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff8cf30fcf0fe0fcb03e03f83fe
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 1279388817
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0c80fe0ff8c0d00c0cf003c43cd
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 1286108897
noncomputable def c1083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf20f38c0d00c00cc03c7032
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  decide +kernel
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 2566108897
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c403100c00ccc330c31
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfceff383cec0c8cf2f3cb3ce
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 3846108897
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf38000f0c3c803f203fc80032300c800f1000c000cc0c03400f2
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 7686108897
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf20f38c0d00c00cc03c7032
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 8966108897
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403100c00ccc333031
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfceff383cec0c8cf2f3cb3ce
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 10246108897
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8032c0c833203c4c0d00c00cc0f30f0d
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cfcfc8ff2c3c8cf20fc83ce
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 14086108897
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00ff03233c800e03c4c0d00c0c3003300cd
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 15366108897
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfceff383ce33cbcf2cf38c0d03c70f130c403003330ccf0c7032
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 20486108897
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f103330cc00c00f0c3c00f1
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00fc3cecf38fce33cbcf23337ccdc0cb00e
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 21766108897
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf20f38c0d00c00cc03c7032
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 23046108897
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3ce33c83f200fcc0dc0c83cc00c00cc03c40f2
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 390108997
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38303cfcb0f233c8ff2c0c8c0d3c343cc00c00cc03c7332
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 582108997
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3030f38003cfcb0f233c8ff2c0c8c0d3c343cc00c00cc03c7332
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 1030108997
noncomputable def c1096tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c00cf0c33c0f0f00c3c330f0fc3c0c0f0003c300f0c0cc00030c00c30c30c3cc3c0f0
noncomputable def c1096tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03330f0c00333030cc3030030c03c33000cc3fc0000cff3c03cf0cf3c0fcf0c0fc00c0c
noncomputable def c1096tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c1096tlll c1096tllr
noncomputable def c1096tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc4c3f1f0fc403f1333c7ccf1c0fc4c0f1003c700f103f330ccc00f3303ccc3f33c0f1
noncomputable def c1096tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf337f0cd0f33730cdcfc3430cd3c3373c0dcc0343c0df3fc4f3f1fcfc4cff10c037330d
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1096tlrl c1096tlrr
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c1096tll c1096tlr
noncomputable def c1096trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c8cf32303c8cc32cff34c03230cc8f3cd0cf3733cd30f37fccd00f3703cdf0f37f3cd
noncomputable def c1096trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c38c30ef0c38cc0e3003bc00ef30383ff2ccfc8cff230fc8ccf20f3cb3cf20cfcb3ff2
noncomputable def c1096trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1096trll c1096trlr
noncomputable def c1096trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f3b0fce33f3bc3cec0f38c3ce03f3bcccec3338cccef033800cec0338c0ce0333803ce
noncomputable def c1096trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf33c3ccccf33f0ccf033330ccc0f33f30cf0c33330cfc033c00ccc033030cc0333
noncomputable def c1096trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1096trrl c1096trrr
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249614) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1096t⟩
theorem c1096tlll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlll.values = true := by
  decide +kernel
theorem c1096tllr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tllr.values = true := by
  decide +kernel
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c1096tlll c1096tllr (by decide +kernel) c1096tlll_closed c1096tllr_closed
theorem c1096tlrl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlrl.values = true := by
  decide +kernel
theorem c1096tlrr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlrr.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1096tlrl c1096tlrr (by decide +kernel) c1096tlrl_closed c1096tlrr_closed
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trll.values = true := by
  decide +kernel
theorem c1096trlr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trlr.values = true := by
  decide +kernel
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1096trll c1096trlr (by decide +kernel) c1096trll_closed c1096trlr_closed
theorem c1096trrl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trrl.values = true := by
  decide +kernel
theorem c1096trrr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trrr.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1096trrl c1096trrr (by decide +kernel) c1096trrl_closed c1096trrr_closed
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249614) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 1222108997
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303ccff233cb3f20f3b3323c3703203c403003303cc30370f2
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 1286109097
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc3c4cf1f3c70fc00c303003f00f1
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfceff383cec0c8cf2f3cb3ce
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 2566109097
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703100c00fcc3f0c31
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfceff383cec0c8cf2f3cb3ce
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 3846109097
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf20f38c0d00c00fc03c7032
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 8966109097
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c3f203c8cf20f38032303430d03c403003f03fc0037032
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 10246109097
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f33c800e0f38c0d00c00fc03c7032
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 14086109097
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce30ff00ec0c8cf20f3b0f130340fc00c3c3003c4ccd
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 15366109097
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f3f3bfce0f38cf2f3cb3ce30340f1c3c70fc00c00fcf0c7032
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 20486109097
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccf20f38c0d00c00fc03c7032
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 21766109097
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccf200383ce30340cd00c00fc03c7032
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 390109197
noncomputable def c1107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33fc83ce33cb332c3cb3f23c340f130340fc00c03300ff3032
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  decide +kernel
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 582109197
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0030c0cff233cb3f20f3b3323c3703203c403003f03fc30370f2
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 1030109197
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4300dc3ff303fc03ff000f1c03f3003c003f00ff0000c033f00ffc003fc
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcccff300fcccfce303ccc3f330f38c0ce00f38c03203f343fcd0c3c80fce
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 1222109197
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0c8cf20f380f100c00fc0ff0c0d
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 1295708837
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf20f38c0d00c000c03c7032
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 1295708857
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c4c3100c000c00c7c31
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ffce033f3ce33cbcf20f38fce
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 1295708877
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3800cf0c3c803f203fc80032300c800f1000c0000c0c03400f2
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 1295708937
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf20f38c0d00c000c03c7032
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 1295708957
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0c40f1c3c703100c000c00c4c31
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ffce033f3ce33cbcf20f38fce
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 1295708977
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c0d3c3403203303cc00c000c0c300f1
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff20f380cf33c83f2ccc80f2c3cb3f2
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 1295709057
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ffce033f3cef3c83ce3f3b032c3c4c0df0c403000f0c3103c4cf2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 1295709077
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033ccf203383ce303703200c003c03c4c32
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 1295709157
noncomputable def c1119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf20f38c0d00c003c03c7032
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  decide +kernel
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 1295709177
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3f203c8cf20f380f130340fc00c003c0ff3032
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 2575708817
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3800cf0c3c803f203fc80032300c8000d000c000f10c03400f2
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 3919708817
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00383ce000f03200c00f13034cf2
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 4559708817
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033ccf200383ce30340cd00c0c3003c7032
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 5199708817
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f38003003f03200c00f13034cf2
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 5839708817
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf00383ce00cc0cdc0c80f100c0c303034cf2
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 7695708817
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8cf2cfc83ceccc8f0dc0c80f100c033030370f2
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 8975708817
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034cf1f3c7f3100c03313cc40f1
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ffce033c3cec0c8cf2f3c8fce
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 11599708817
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33373f130370f100c00f003c43f1
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c303cc0f3ce33cb00e0f38003
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 11919708817
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f3b3f23fc8303c3cb032ccc8c0d00c00f13c34cf2
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 12239708817
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c333003c3ce00380ce00cf03203343cd03c403030c0cf03034cf2
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 12559708817
noncomputable def c1131tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0f0f0fc3c3c0f0000c000f0303c030f0
noncomputable def c1131tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc433f13cfc400f1f33c0c3f0f0fc003f1
noncomputable def c1131tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52464) c1131tlll c1131tllr
noncomputable def c1131tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf334f0cdfc3343c0d3ffc7fff10c03430cd
noncomputable def c1131tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc8c032330c8f3cdff33403cd0cf37f3cd
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1131tlrl c1131tlrr
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1131tll c1131tlr
noncomputable def c1131trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x338c30ef0c38cc0e0f3c8c00ef003bcc0e
noncomputable def c1131trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc0033c00cfcccef03380cce3333803ce
noncomputable def c1131trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1131trll c1131trlr
noncomputable def c1131trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333f030f0033f0c0fc003c0c0f00c3f0cf3c0ccf00f3f30cc0c33c30cccc3300ccc000f
noncomputable def c1131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c1131trl c1131trr
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 6 3 2 0xfcf0fc300), c1131t⟩
theorem c1131tlll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlll.values = true := by
  decide +kernel
theorem c1131tllr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tllr.values = true := by
  decide +kernel
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52464) c1131tlll c1131tllr (by decide +kernel) c1131tlll_closed c1131tllr_closed
theorem c1131tlrl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlrl.values = true := by
  decide +kernel
theorem c1131tlrr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlrr.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1131tlrl c1131tlrr (by decide +kernel) c1131tlrl_closed c1131tlrr_closed
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131trll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trll.values = true := by
  decide +kernel
theorem c1131trlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trlr.values = true := by
  decide +kernel
theorem c1131trl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1131trll c1131trlr (by decide +kernel) c1131trll_closed c1131trlr_closed
theorem c1131trr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trr.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c1131trl c1131trr (by decide +kernel) c1131trl_closed c1131trr_closed
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 14095708837
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33c7cf130340f100c303030330f1
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03ff3ce33cbcf20f38fce
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 14095708857
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c4c3100c0c0cc0c7c31
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03ff3ce33cbcf20f38fce
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 14095708877
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf20f38c0d00c0c0c03c7032
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 14095708937
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c8cf20f380f100c000c3030c0d
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 14095708957
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3ce03fccf2c0c80f20fc830d0034c0d3f300303030ccc03c4032
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 14095709057
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffff380ffcf3bcf20f38fcec0cb0f13037c3100c0c3c03c4cf2
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 14095709197
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf20f38c0d00c0c3c03c7032
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 15375708817
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff33c83ce303403003c7032
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 16719708817
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300303fcc0e0f3b3ce303703200c00f1c3c4cf2
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 17359708817
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc033c0cc3ce0038c0ecf3b03203370cdc3c403030c00f13034cf2
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 17999708817
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f3c4c0df0370f100c303003c4cf1
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcfcef3c83cecf3bfce
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 18639708817
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8cf2c334ccdf3370f13037c3000c0c3003c40cd
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc033f0ccc3fcf38fce003b00e0f3bfce
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 20559708817
noncomputable def c1144tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13fc3ff003c43f000c00f0c3c33f0
noncomputable def c1144tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f34c0dcfc4ff1ffc4ccd
noncomputable def c1144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1144tll c1144tlr
noncomputable def c1144trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf380cec33bcf2ff3703233cb00e
noncomputable def c1144trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc03f3f3bfce000c0ff
noncomputable def c1144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1144trl c1144trr
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1144t⟩
theorem c1144tll_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tll.values = true := by
  decide +kernel
theorem c1144tlr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tlr.values = true := by
  decide +kernel
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1144tll c1144tlr (by decide +kernel) c1144tll_closed c1144tlr_closed
theorem c1144trl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trl.values = true := by
  decide +kernel
theorem c1144trr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144trr.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1144trl c1144trr (by decide +kernel) c1144trl_closed c1144trr_closed
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 21199708817
noncomputable def c1145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4ff0ffc00f1c3c03f000c0c3003c33f0
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf334c0dcfc4ff1ffc40cd
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1145tll c1145tlr
noncomputable def c1145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce003b00e0338cf23f37fcdc0cbcf2
noncomputable def c1145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc033cf38fceff3803f
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tll.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tlr.values = true := by
  decide +kernel
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145trl.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145trr.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 21391708817
noncomputable def c1146tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13fc3ff003c43f000c00f0c3c33f0
noncomputable def c1146tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf34c0dcfc4ff1ffc4ccd
noncomputable def c1146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1146tll c1146tlr
noncomputable def c1146trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcec3383cecf3b00ec0c8cf2f3c80ce
noncomputable def c1146trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc03f00ccc33f0cc0ff
noncomputable def c1146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1146trl c1146trr
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tll_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tll.values = true := by
  decide +kernel
theorem c1146tlr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tlr.values = true := by
  decide +kernel
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1146tll c1146tlr (by decide +kernel) c1146tll_closed c1146tlr_closed
theorem c1146trl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146trl.values = true := by
  decide +kernel
theorem c1146trr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146trr.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1146trl c1146trr (by decide +kernel) c1146trl_closed c1146trr_closed
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 21839708817
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ff0f38cf2c03b3ce33373f130370f100c00f10fc7032
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 22479708817
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdcfc4c0d03370f100c0c3003c43f1
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff3ce00cf00ec0c8cf200383ce
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 24719708817
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff3fc8cf2cfc83ceccc8f0dc0c80f100c033030370f2
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 25359708817
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033803ce300c80fcd0ff3430f20c03400f103fc40ff0000c033f00ffc033cd
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fff0fff00ffc00ffc03ff03ff33fccc3f303fccc0f303f38cfce00fcf003f
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 22108817
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc83cec3c8cf2cfc8f0dc0c80f100c03303037332
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 159708817
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33403f130fc4300d3c0c7f031000c0c031cc0c400f1
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc0f300303c0c3f0300f38c3ce0c3cb30f2300383003
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 223708817
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333c83f20f3b03200c00f130340f2
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 7967708817
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0cb332c3c8c0d00c033003c4f0d
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c33fc83ce0c0c3c3
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 20767708817
noncomputable def c1155tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc40ff1c3fc4f3f10cfc733f1fcfc400f130fc3c3f000fc00030303c3c0f0c0fc300f1
noncomputable def c1155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00e0c3cb30f2fcf3733cd3cf34c032fc334300d3c334fff10ffc73ff1fffc433cd
noncomputable def c1155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1155tll c1155tlr
noncomputable def c1155trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf033cc0ff3030cc0cf003fc00f3303c000fc3ce0000f03cef033803ce30f3bc003
noncomputable def c1155trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ffc00fc00ff30f0c03c3c0f0fc3c33030cff03ffc0c3f0333c0fcf03cfc0fc0c3
noncomputable def c1155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200451) c1155trl c1155trr
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1155t⟩
theorem c1155tll_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tll.values = true := by
  decide +kernel
theorem c1155tlr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tlr.values = true := by
  decide +kernel
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1155tll c1155tlr (by decide +kernel) c1155tll_closed c1155tlr_closed
theorem c1155trl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trl.values = true := by
  decide +kernel
theorem c1155trr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trr.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200451) c1155trl c1155trr (by decide +kernel) c1155trl_closed c1155trr_closed
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 415708817
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3830333cb3f23fcb032ccc8c0d00c00f13c370f2
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 8159708817
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x15d61f4db3900574e8536ce4000585339d210001474ce748400057d339d210057401d36ce400004ce20501000140000283400000000c5010000000000c0000004ce4030000000e403140400054ce40a0d
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x50001d32a0001533a14ca800003a14ce160052800001c0800000074ce1675b5800006078015d01850c6d00574e61431b4575b6187d64d15d6c061f5934575b3987d64d15d6d33a15934015d61850c6d
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96048353760845) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d6d60006187e75b59339861f8574c61861f5215d3006187d48574c39861f520001587d339d8014a8533a14215d3000187d48014a1d33a14200574e61f4cc8015d6187d33200529f4ce8508574c4ce61f52
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x575b3986145b15d6d8618516c575b4ce6145b00001f4ce405c575b0006145b15d6c0618516dd6d6853398860000074ce200dd6d61d33988675b58e61861f9d6d66186187e75b59f4ce6218000085338803
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 517689613621374) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1498969264946) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x4ce85861f3987c061f61860e61801861339800060e85361f4c01d34ce4214ce7d33874ce0001c0000), (unpackWindows 4 3 6 0x574575b000140000), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96048353760845) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 517689613621374) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1498969264946) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 20959708817
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x57607d36ce4575b0001d64d0057401d36ce400051d339d2100015f4ce7484015d61f4db39000153391283400004ce20501000140000283400000000c5010000000000c0000004ce4430000000e443140400003a050c15
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x74ce1675b580000607800007d31c7020000071c71c0800004c71c7020000207d31c08015d61850c6d00576061431b4575b3a07d64d15d6d861f5934575b8187d64d00574061431b4014a00000702
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96048379319885) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xc4ce81f520001587d339d8574c81861f5215d3006187d48574c61861f5215d30e8187d48014a1d33a04600529f4ce8118015d8187d33200574061f4cc8015d6187d33200000e81f4cc8574c00061f52
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x575b8186145b15d6ce818516c575b0186145b0001533a050ac575b0006145b15d6d8618516dd6d64ce8187e0000074ce200dd6d68186187e75b58061861f9d6d66186187e75b58e81861f800007d339117
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 517689588455550) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474956074) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x133a03a07e061f6187c061f3a06206186186006180006207d361f4c01d34ce45f4ce1d339f4c74c71c71c70001c0000), (unpackWindows 4 3 6 0x574575b000140000), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96048379319885) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 517689588455550) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474956074) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 543708817
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033fc83ce0fcb0f233cb3f2ccc8032c0c8c0d00c00f13c340f2
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 607708817
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c0cff233cb3f20f3b032ccc8c0d00c00f13c370f2
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 735708817
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccf03233c80ce03c4c0d00c0cf03fc03cd
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 799708817
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03303ccc03ce0c3cbc00e3c0cc300d3c33400f1000c3f0310cfc4c032
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 863708817
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccff20f3b03200c00f13034cf2
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 1055708837
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f34c0d03c43f13c3400c0c300f000c03300fc00cc
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccf3cec3383ce30ccff2c038cf2cccb0f2cfcb30e
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 1055708857
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83323f34f0d333403230343f100340cc00c00f003c430d
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf33cf3b0ce0f38c33c03b3f23fc8cf203cb0f20fcb30e
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 1055708877
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb0323334fcdccc83f130340cc00c00f003c4f0d
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf33cf3803330cf30ec33b00e3fc800e0c383ce
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1055708937
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cb3323c34ccd3f340f10fc40f000c03300330c0d
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c33c03b30e33cb3f23fcb0ce
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 1055708977
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333203cb0323334fcd0cc83f130340cc00c00f003c4f0d
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf330f3b3ce30cf00ecc3b3f233c83f23fcb0ce
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 1055708997
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc8f0d3334fcd03c43f100c00f00330c0d
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c33c03b30e33cb3f23fcb0ce
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 1055709037
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c34ccd0fc40fc03c4c0d30f3cf0ffc3f3000c3c3003c0f3c
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf33cf3b0ce0f38c33c03b3f23fcb0f2c0cb33233cb30e
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 1055709057
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc8f0d3334fcd03c43f100c00f003f0c0d
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c33c03b30e33cb3f23fcb0ce
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 1055709137
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cb3323c34ccd3f340f10fc43f000c00f003f0c0d
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c33c03b30e33cb3f23fcb0ce
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 1055709157
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032ccc8f0d3334fcd03c43f100c00f003f0c0d
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c33c03b30e33cb3f23fcb0ce
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 1055709177
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccb0f23334fcdc0c83f130340fc00c00f003c4f0d
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccc3cecf38c33c03b30e0fcb3f23fcb0ce
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 1055709197
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cb3323c34ccd3f340f10fc43f000c00f003f0c0d
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc3f3cf38c330ccf30ec338ff233cb3f2c0383ce
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 1119708817
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3833333cb3f23fcb032ccc8c0d00c00f13c370f2
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 1183708817
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38333cfc8cf20fc8ff203cb032ccc8c0d00c00f13c370f2
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 1247708817
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30f3b3f23fc8333c3cb032ccc8c0d00c00f13c34cf2
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 1318108897
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccf20ffb3fec3c4c0d00c0ccc03c7032
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 2598108897
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c403100c0cccf330c31
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cffefff83fec0c8cf2f3cb3fe
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 3878108897
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30032300c8300d0033700cd0cf3000f1000c030300c33300f1
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033c0ffec3ff8c00fc00f803fe0c3c833f2000fb03fe
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 7718108897
noncomputable def c1182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fec03f03233c803e03c4c0d00c0c3033300cd
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1182t⟩
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  decide +kernel
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 8998108897
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb00f0ff8cf2f3c8ffe3037c3103c7ccc00c0ccc30c7032
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 14118108897
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffb03f00fb03233c83fe03370f13034ccc00c0c3003c70cd
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 15398108897
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcffefff83fe33cbcf2cff8c0d03c70f130c40303333cccf0c7032
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 21798108897
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3ffbffef3cb03233c83fe3034cf1f3c7ccc00c0ccc03c7c0d
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 23078108897
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf20ff8c0d00c0ccc03c7032
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 7718108997
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff830fcfcb0f233c8ff2c0c8c0d3c34fcc00c0ccc03c7332
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 20518108997
noncomputable def c1189tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c0f0f0f03c300f0303c030f0cccc33c300ccc33030000c030300f0c000f0
noncomputable def c1189tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c0c0cc33300cff3c0300c0f0303cf0cf3c0ccf0033c30cf0f33c0fcf0
noncomputable def c1189tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1189tlll c1189tllr
noncomputable def c1189tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f13cfc7c3f1c0fc4c3f10cfc400f1c03c43ccc0c33330cccf33003f1
noncomputable def c1189tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccd33337f0cdcc334f0cd03334c0cdf033400cd0c0343c0dc033430cd
noncomputable def c1189tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1189tlrl c1189tlrr
noncomputable def c1189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1189tll c1189tlr
noncomputable def c1189trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd300cb33cdf0f3433cd3cf3403cdc0f34fccd0f3373ccdff334c3cd
noncomputable def c1189trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3ef30f80c3e300fbc03ec30fb3cf2000fb30f230cc830f20f3cb003e
noncomputable def c1189trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1189trll c1189trlr
noncomputable def c1189trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fec0ff8ccfe033fb0cfef33fb00fe303fbc33ec0cf8c33e003fbc0fe
noncomputable def c1189trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33ff0cfc033f330ffcc3fc0cffc03f030ff003ff0ff8003f300ff0c3f
noncomputable def c1189trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c1189trrl c1189trrr
noncomputable def c1189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1189trl c1189trr
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1189t⟩
theorem c1189tlll_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tlll.values = true := by
  decide +kernel
theorem c1189tllr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tllr.values = true := by
  decide +kernel
theorem c1189tll_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1189tlll c1189tllr (by decide +kernel) c1189tlll_closed c1189tllr_closed
theorem c1189tlrl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tlrl.values = true := by
  decide +kernel
theorem c1189tlrr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tlrr.values = true := by
  decide +kernel
theorem c1189tlr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1189tlrl c1189tlrr (by decide +kernel) c1189tlrl_closed c1189tlrr_closed
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1189tll c1189tlr (by decide +kernel) c1189tll_closed c1189tlr_closed
theorem c1189trll_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trll.values = true := by
  decide +kernel
theorem c1189trlr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trlr.values = true := by
  decide +kernel
theorem c1189trl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1189trll c1189trlr (by decide +kernel) c1189trll_closed c1189trlr_closed
theorem c1189trrl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trrl.values = true := by
  decide +kernel
theorem c1189trrr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trrr.values = true := by
  decide +kernel
theorem c1189trr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c1189trrl c1189trrr (by decide +kernel) c1189trrl_closed c1189trrr_closed
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1189trl c1189trr (by decide +kernel) c1189trl_closed c1189trr_closed
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 1318109097
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbcf2c0c8cf20ff8c0d33c7cf1f3f0030c0c0cfc03c7c0d
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 2598109097
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c703100c0cfcf3f0c31
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefff83fec0c8cf2f3cb3fe
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 3878109097
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc0ff3c83fe3ff8c0dc0cbcfc00c0cfc03c4cf2
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 8998109097
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf20ff8c0d00c0cfc03c7032
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 10278109097
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c4c0d0334cfc00c0c30f0c00f1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3fecffb03ec0c8cf200f8c3e
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 14118109097
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33370f130340cd33f3cfc00c0c30f0c00f1
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff3fe3ffbffe00fb03ec0c8cf2f3c83fe
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 15398109097
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0fc3fe33cbcf23ff80f13037cfc00c0cfcf0c7032
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 20518109097
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf20ff8c0d00c0cfc03c7032
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 21798109097
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc3fecff803ec0c8cf2c0fb0cd30340cd03c403030c0cfcc3c4ccd
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 7718109197
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83fe33cb332c3cb3f23c340f13034cfc00c03303ff3032
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 20518109197
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4300dcfff333fc0fff000f1cc3f3303c0c3f00ff0000c033f00ffc033fc
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffccffe303fcc3ff30ff8c0fe00ff8c03203f343fcd0c3c80ffe
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 1327708837
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccf20ffb3fec3c4c0d00c300c03c7032
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 1327708857
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f1c3c4c3100c300c00c7c31
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333f3fe33cbcf20ff8ffe
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 1327708957
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3ffbcf20ffbffec0c80f13034c3100c300cf0c4cf2
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 1327708977
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8c0df03703203c4cf100c3030c033cf1
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe303fc0ff3f83fef3c80fe33f8ffe
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 1327709057
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fffe333f3fef3c83fe3ffb032c3c4c0df0c4030c0f0c3103c4cf2
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 1327709077
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230cbcf13037c0d03c70f100c3030c0f0cf1
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fffe303cccf0ffb3fef3c80fec3f8ffe
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 1327709137
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34c0d33c7cf1f03703c03c4cf000c3030f3c30f1
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fffecff8ffe303c0fec3f8cf2ff37032f3c83fe
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 1327709157
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffff8ccf0ff8cf2f3c8ffef037cf130340f100c303c33c7032
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 1327709177
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccf20ff8c0d00c303c03c7032
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part157
