import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1073M : Machine 4 := unpackMachine4 760768677
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c103f4ffcfff00c100f00fc00c3c300fc03fc
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cccfef3f8ffefff4c32f3f43fd3ff4c3e
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 709576677
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3043c1c3073fc0304cc1c3f303c03f3c3000c303000f03fc
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcef0ccc0efff4c3233383fdcff4cfd3f07fc1f3f4ffd
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 712776677
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1f3043c1c3070010304cc10ff00fcc3f003c00c3c30c0f33fc
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3bc33303bffd30c8ccecff7cfd0ff70fdff0703d33f4ffd
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 715976677
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f4fc10f073c1ff040c10ff33fc03f0030f0c003cc3f30c1
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfce30cc3cec338ccecf38c0e003b00ec0c8ffdfff403230c80ce
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 731976677
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f433fd03ff000c103f04fff0000f0f0f0000c3f0303cfc003fc
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc33ce0ff38f03300c380f0e0fff43032030c830ce
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 741576677
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f040fcf3f003c00c3c30f0f03fc
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cccfef3f8ffef0c8c3e3ff7ffd30cbc3e
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 744776677
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c13307cc103073fcf0070c1c3f303c03f3c3000c303000f03fc
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330fbffd30c8cfecff7cfd0ff7c3d3f07fc133f4ffd
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 747976677
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c133f7cfd03f03fc00c3c3000f00c1
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffe30fbc3efff4c32f0c8cfe
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 757576677
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c10f040fc00c3c3000f03fc
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ff8c320ff4ffdfff4c3e
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 760776677
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c103f40fc00c3c3000f03fc
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ff8c320ff4ffdfff4c3e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 709584677
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33070fc03070c100f303c00c3030f0c00fc
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fceff38c0e33f7cfd30c83ce
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 715984677
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfd00c80c100c3c3000f30c1
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffce30cf3ce033b0ce0f38fce
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 731984677
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ba3a2480005f743820000ee50e080088f77de522ce000f694003b1d7de501160000e0807ced8ebf001f23dde7b007cb98ebf0047201eef40000000018059d20000600002000058c01f2c75e7b00000003201
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xec77334c003bafbcd3000fbbef34c8b38000483000ee63b998003ed8ee6600223dd32ecf99ed8e65e01f23db1d38f99b98e65e0001bbee9180003afba1e0000c7728780020f7472e01f2c731d38f99807b65e
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656770590) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x31dcddf6ebec03d8f7763ae3dd36c7398e1ed8c7300018000), (unpackWindows 7 3 5 0x3e4008808b22ce001c0020000), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656770590) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 741584677
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8c32f0f8ffe33f7cfc030403c00c3c3033f3cfd
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 744784677
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0ccc320ff8ffe0304cfd00c3c3000f3cfd
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 747984677
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3fbc3e33f83fe30c8cfdf3f403c00c3c300307c32
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 757584677
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c100f00fc00c3c300fc03fc
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8cfef3f4c3230fbcfe
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 8386392677
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fd00304f0fd3fcf00f3c0fcf3ff3c3ccf3f03c0ccf0003c000c3f0303c0f3f33c
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffc33ff00f3c33c33cf3c0ccf3f2fcfcbf0f2fc0c8f0f20cfcbf033
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 9666392677
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x998e94bf502674a52fd400052eedc500014bbb6940020f786ad046601d2fd4004d2ee9ec0000000c804002000058c00000000601674800018000223de26d08b38003da5
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x133ed294a5f8cfa000e9bd33e8074a5f00223a5dd3c004d29774f4cfa3a5297c0005ddb4830001bc3624c119807bee202663a5fae8099d297eba22ce000120c045807bc1f
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3d8f78a52e3a5e94a0e9400e94bb80018000), (unpackWindows 8 3 5 0x46604cc008808b0012459c0020000), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 16066392677
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc32f0cc3ff0304cfd00c3c3000f3cfd
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 18626392677
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30c8cfdf3f403c00c3c300307c33
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 1039048677
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c3f0cfcf3f003c00c0cf0f3c00fc
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33303bc0ec0cffcd0f373cd3f34c32
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 1039056677
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3400103070c100f0cfc00c0cf0f3c3cfc
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330cbc0ec0ccfcdc3343cdcf37fcd
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 1039128677
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc3330c8ffdfff7c0e0304cfcf3f3cf000c0cf000f03fd
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 1039136677
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1f3f3c01030403cc0f0cf000c3030f3c0cfc
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033f0cfffd30cbc0e0ff73fdf0f4cfdf3f4ffd
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 1048688677
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc32f0380c100c003c33f0c0d
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 1048768677
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef0ccc3200f4c3d3038cfc030403c00c00f003f03c1
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 1048776677
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef0ccc3230f40fd30380c10f040fc00c003c33f003d
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 8735040677
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc0ef0cc0c100c003c33f0c32
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 11295040677
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80c10f040fc00c00f000f0cfc
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc33003c0330038c0ef038c33
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 12575040677
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f00ccc0ef03bc330f04cfc030403c00c00f003f0c32
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 21535040677
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30ffc0e30c8c0ef0cccfc030403c00c00f003f03c1
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 24095040677
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0e33c8c0e3cc83c130c80f23ff00fc33f003c00c00f00cf00c1
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fc03f30fc33ffccfc330cccccefc380cef33bcf3
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 25375040677
noncomputable def c1106tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043fc3ff00c10cf00fc00c03f000f0cfc
noncomputable def c1106tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce3c3bf0e3338c0e3cc8cf23fcbc0e
noncomputable def c1106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1106tll c1106tlr
noncomputable def c1106trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0fcfff300fc0f3ff3bc33fccfcf3
noncomputable def c1106trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0cfcf3ffcfccff
noncomputable def c1106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c1106trl c1106trr
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106tll_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tll.values = true := by
  decide +kernel
theorem c1106tlr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tlr.values = true := by
  decide +kernel
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1106tll c1106tlr (by decide +kernel) c1106tll_closed c1106tlr_closed
theorem c1106trl_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106trl.values = true := by
  decide +kernel
theorem c1106trr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106trr.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c1106trl c1106trr (by decide +kernel) c1106trl_closed c1106trr_closed
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 1061496677
noncomputable def c1107tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7330c8b0bed60026e700070f0c8b05df63c322c177d800058c0000000060177d8000180000800016300458009b9c
noncomputable def c1107tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe58075bcc5df6cc31710007470c5c45df71c3171177d8f0c5c4001d1c322c177dc70c8b0001c3c31710007330c5c4
noncomputable def c1107tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1614290143408) c1107tlll c1107tllr
noncomputable def c1107tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x177d8f0c62d00018631c440020f0c62d001c3c318b6fb5b235bcc0396c656f32fb5b195bcc0396c8d6f300000003201
noncomputable def c1107tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xe5807865d00018631ce40006191739011601e1974007470c62d001ccc318b577db30c62d00091c318b577dc70c62d
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590399021) c1107tlrl c1107tlrr
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3278536924108) c1107tll c1107tlr
noncomputable def c1107trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36bb8003c6dbed6c8e19748bb8003c6d72ee000f1b4045b23865d0116c6619740e5b19865dbed6c6619740e5b23865d
noncomputable def c1107trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36bb8000da601160000e0afb5800038222ee0003699cbbe191c6d72ef86331b76bbe18cc6d22ef86471b76bbe191c6d
noncomputable def c1107trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600189750381) c1107trll c1107trlr
noncomputable def c1107trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36bbe18cdd672ee000f75b6bb8003dd672ef86337580e5b2389b2bed601e26c80e5b1989b2bed6c6626cafb5b2389b2
noncomputable def c1107trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36b9e191ae372e78632b8f6b9e18cae372e78646b8dcb98003ae3daef86477588b38000483dace000120f6b98003ae3
noncomputable def c1107trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974579305942) c1107trrl c1107trrr
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61606431154) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3278536935005) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x191c319800f18646386330c1e1986300018000), (unpackWindows 10 3 5 0x177ded7772ee45dc0075f6b0396022c0020000), c1107t⟩
theorem c1107tlll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlll.values = true := by
  decide +kernel
theorem c1107tllr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tllr.values = true := by
  decide +kernel
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1614290143408) c1107tlll c1107tllr (by decide +kernel) c1107tlll_closed c1107tllr_closed
theorem c1107tlrl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrl.values = true := by
  decide +kernel
theorem c1107tlrr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrr.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590399021) c1107tlrl c1107tlrr (by decide +kernel) c1107tlrl_closed c1107tlrr_closed
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3278536924108) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trll.values = true := by
  decide +kernel
theorem c1107trlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trlr.values = true := by
  decide +kernel
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600189750381) c1107trll c1107trlr (by decide +kernel) c1107trll_closed c1107trlr_closed
theorem c1107trrl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trrl.values = true := by
  decide +kernel
theorem c1107trrr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trrr.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974579305942) c1107trrl c1107trrr (by decide +kernel) c1107trrl_closed c1107trrr_closed
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61606431154) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3278536935005) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 1061504677
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ccdf337ffcf3f03fc0307c3cffc003cf3c0030f0c0cf03fc0cfc
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3f0cccf33ff8cfef3fbffe3cfbc3e0cfbc32ff34c320ccbf3e
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 1061568677
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c3000f0cfc
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3233f7cfd30cbc3e
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 1061576677
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04cfd0ff3ffc03040fc33f003c00c3c30f0f3cfc
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3333fbcfe3ffbc3230fbffd0ff4ffd30cbc3e
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 1061584677
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8c32f0f8ffe33f7cfc030403c00c3c3033f3cfd
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 1080768677
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043fc03040fc00c03f000f0cfc
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ff8c3e33f43fd30cbc3e
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 1080776677
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfe3ff8c3e0ff4c32f0f80fd03043c133f003000f00fc0ff0cfd
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 6203840677
noncomputable def c1114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fc00f00fc00c00f0c3c30fc
noncomputable def c1114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff23f07fc1c3043c1cf04c32
noncomputable def c1114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1114tll c1114tlr
noncomputable def c1114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c1114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf003f00f033fccf
noncomputable def c1114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1114trl c1114trr
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114tll_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tll.values = true := by
  decide +kernel
theorem c1114tlr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tlr.values = true := by
  decide +kernel
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1114tll c1114tlr (by decide +kernel) c1114tll_closed c1114tlr_closed
theorem c1114trl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trl.values = true := by
  decide +kernel
theorem c1114trr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trr.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1114trl c1114trr (by decide +kernel) c1114trl_closed c1114trr_closed
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 12603840677
noncomputable def c1115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043fc3ff00c10cf00fc00c00f000f0cfc
noncomputable def c1115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f8f3efcf8ff23cc8cf20fc8c3e
noncomputable def c1115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1115tll c1115tlr
noncomputable def c1115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cfffef3f83fe3ff8033
noncomputable def c1115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c1115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1115trl c1115trr
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115tll_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tll.values = true := by
  decide +kernel
theorem c1115tlr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tlr.values = true := by
  decide +kernel
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1115tll c1115tlr (by decide +kernel) c1115tll_closed c1115tlr_closed
theorem c1115trl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trl.values = true := by
  decide +kernel
theorem c1115trr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115trr.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1115trl c1115trr (by decide +kernel) c1115trl_closed c1115trr_closed
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 15163840677
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fff00c130c8cfc00c003cf0f3cfc
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fef0f8cfef3f8ffe
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 25403840677
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c10f04c3203f0cfc00c03f000f03fc
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3f333fc3ff0ff8ffef0f80fe33fbc33
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 4927040677
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c3e0f04c3200f8cfc0ff003c00c03f003f00c1
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf0f3ccf30fcc0cf3ffbc3303f8cfe0ff80f3
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 6207040677
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04cfc03070c100f00fc00c00f0c3c30fc
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f00f033f0cf00cfc3330c8c3ef0f800f
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 8767040677
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc3cf3f3c33f3c3c00c003c30f033c
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333fcf230cbc3233cbc3e
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 11327040677
noncomputable def c1121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f03fc3ff033c00c03f000f00fc
noncomputable def c1121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf8cf230c83323cc8ff2
noncomputable def c1121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1121tll c1121tlr
noncomputable def c1121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fccc0f333cfffe33fbcfe3ffbc33
noncomputable def c1121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cfffcfc0ffc3cccf
noncomputable def c1121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1121trl c1121trr
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tll_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tll.values = true := by
  decide +kernel
theorem c1121tlr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tlr.values = true := by
  decide +kernel
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1121tll c1121tlr (by decide +kernel) c1121tll_closed c1121tlr_closed
theorem c1121trl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121trl.values = true := by
  decide +kernel
theorem c1121trr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121trr.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1121trl c1121trr (by decide +kernel) c1121trl_closed c1121trr_closed
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 12607040677
noncomputable def c1122tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043fc3ff00c10cf00fc00c00f000f0cfc
noncomputable def c1122tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe3cfbf3e33f8c3e3cc8cf23fcbc3e
noncomputable def c1122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1122tll c1122tlr
noncomputable def c1122trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff3cfff3003c333fff8033f0cff33
noncomputable def c1122trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0c3cf0ffc3cccf
noncomputable def c1122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1122trl c1122trr
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tll_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tll.values = true := by
  decide +kernel
theorem c1122tlr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tlr.values = true := by
  decide +kernel
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1122tll c1122tlr (by decide +kernel) c1122tll_closed c1122tlr_closed
theorem c1122trl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122trl.values = true := by
  decide +kernel
theorem c1122trr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122trr.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1122trl c1122trr (by decide +kernel) c1122trl_closed c1122trr_closed
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 21567040677
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043fc03040fc00c03f000f0cfc
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ff33fcffe30fbc3e33fbc33
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 24127040677
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c10f04c3203f0cfc00c03f000f03fc
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff3ffbc33f0f8cfe0ff83f3
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 25407040677
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320ff00c10f040fc00c03f000f0cfc
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ff33ffc33f0f8cfe3ff83f3
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 1141464677
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0ff00c10f0403c00c0cf00fc00fc
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3fe3ff80fe30cb03e30f8cfe
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 2370288677
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ccf0f3cfcf303c00c303000f033c
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cbcf2f0cfccd3307cc13334c32
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 3650288677
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf2f0ccc323337ccd33c80c1fcf3001ccf003000f033c3cf30c1
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 4930288677
noncomputable def c1129tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33c000f0033c30cf33330000c003300ccc0f330
noncomputable def c1129tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33340ccd3333430cd03304c0cdf033730cd
noncomputable def c1129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1129tll c1129tlr
noncomputable def c1129trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf2f03c830f2cc3c83032cf334c032f00c8c0f2
noncomputable def c1129trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc3cf00fccc3cf0330f3cb3cf2cc0cf300f
noncomputable def c1129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c1129trl c1129trr
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1129t⟩
theorem c1129tll_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tll.values = true := by
  decide +kernel
theorem c1129tlr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tlr.values = true := by
  decide +kernel
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1129tll c1129tlr (by decide +kernel) c1129tll_closed c1129tlr_closed
theorem c1129trl_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129trl.values = true := by
  decide +kernel
theorem c1129trr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129trr.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c1129trl c1129trr (by decide +kernel) c1129trl_closed c1129trr_closed
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 6210288677
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13cf3f3c030433c00c003cc0f333c
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cb033f0ccc32f304ccdf334cf2
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 8770288677
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf2f0cfc32f334c3233c80c13cf3f3cf0f003000f0c3c0cf0ccd
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 10050288677
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3233cbc330304c0d00c003c0cf0ccd
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 12610288677
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cfc33003cccd30c833c00c003c0304cf2
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 15170288677
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33cbccd30cbcf20304f3cfcf003c00c3c300cf0ccd
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 16450288677
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f3cfcf3c01c0f033c00c303000f333c
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cbcf2f0cfccd3307cc13334c32
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 17730288677
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33c8c32f0cbcf23337f3c030433c00c003c3cf3ccd
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 19010288677
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccf2f334c32f3cbf3c030433c00c003c3cf0ccd
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 22850288677
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30c8cf2f0cc0c100c003c0cf0ccd
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 2370296677
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304f0c1f0cf00c013f004003cf00f00330000c3c030f0cc0033c
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0333c03f30320c3cb30f20c33730cd3f304030df0c343032
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 3650296677
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3007cc01c0cf3c00103004003cc00f00330000c30030c0cc0033c
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0ccf00f0c33430320c3cbccc100c340cc1c0307c0c1c3307030d
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 2) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 6210296677
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3040cc103004fc0100307c03c00cf3c330000c00330000f3c33c
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0333c03c30f2cc3cbc033cc334303200c37c30d0c3373032
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 2) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 8770296677
noncomputable def c1142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10cf0f3cfcf0c3c00c033000f3c3c
noncomputable def c1142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337f0d333430d0034c0df034f0d
noncomputable def c1142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1142tll c1142tlr
noncomputable def c1142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f32ff34c32f0cbf32
noncomputable def c1142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c1142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1142trl c1142trr
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1142t⟩
theorem c1142tll_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tll.values = true := by
  decide +kernel
theorem c1142tlr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tlr.values = true := by
  decide +kernel
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1142tll c1142tlr (by decide +kernel) c1142tll_closed c1142tlr_closed
theorem c1142trl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142trl.values = true := by
  decide +kernel
theorem c1142trr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142trr.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1142trl c1142trr (by decide +kernel) c1142trl_closed c1142trr_closed
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 10050296677
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3334fcd303430d3c34001030403c00c03300cf000d
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ff0cff333cc8cf23fcbcf3
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 12610296677
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc8cf23334fcd30c8001030403c00c03300cf030d
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003ff3300cfc33f3ccc0f
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 15170296677
noncomputable def c1145tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5cf2cd5a2c173c8f568b0001ccd5a2c173cc6b68b05cf2cada2c000746b68b0001c3d5a2c173c8eb68b05cf204da2c00070eb68b05cf2000163000000001805cf20000600002000058c001c04da2c000732b68b0
noncomputable def c1145tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x173cc7565c45cf2cd5971000747565c45cf23d5971173cc6b65c4001c3d5971000733565c45cf2cad971173c8eb65c4001ccad971173c81365c45cf31d5a2c000701365c4001c3ad971000746b65c4
noncomputable def c1145tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953851568) c1145tlll c1145tllr
noncomputable def c1145tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x173cb35662d5cf23d598b4007335662d5cf31ad98b573cb2b662d001d1ad98b40070f5662d5cf23ad98b573c813662d001c3ad98b67958009b1d00009b31c440458009b1d000804d98b400732b662d
noncomputable def c1145tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xe5d99ab4d039601ead36795807ab4d039768d6d340e5d995b4d9e576656d36795da35b4d039601d6d3400056d17390001ab45ce40006acc7395cf31d598b400056cc73900009b45ce67958075b4d
noncomputable def c1145tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953850925) c1145tlrl c1145tlrr
noncomputable def c1145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1145tll c1145tlr
noncomputable def c1145trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcae7ab475972b9d6d1d6572e7ab475972b9a6d1d65cae7ab33595cb9a6d1d6572e75b475972b9d6ccd65cae69b33595cb9d6ccd65cae6000f5940e5da3ab4d9e5768ead35cb98003d6572e69b33595cb9eaccd65
noncomputable def c1145trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2795da3a9da9e57666a7680e5da3a9da9e5601ea76a795da359da039601ea7680e5d99a9da9e57665676a79580759da0397665676a79580099da9e560000e080e580099da039601d67680e5da359da
noncomputable def c1145trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1145trll c1145trlr
noncomputable def c1145trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32b9d6d1cd7cae69b4735dcb9d6d1cd7cae7ab3335f2b9d6cccd772e7ab3335dcb9a6d1cd7cae69b3335f2b98003cd772e69b3335f2b98000ca7cace000120dcb98000ca772e6000f35dcb9d6cccd7
noncomputable def c1145trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32b9ead1aebcae75b46badcb9ead1aebcae69b46baf2b9eaccaeb72e69b46badcb9d6d1aebcae75b32baf2b9a6ccaeb72e75b32baf2b98003aebcae7ab4735dcb98003aeb72e69b32badcb9eaccaeb
noncomputable def c1145trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974052134103) c1145trrl c1145trrr
noncomputable def c1145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 597939979395) c1145trl c1145trr
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2720284650317) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x2d1d599a00f51d599ab0f568d6ccad875b0136b46b665403aead1ada29b4756656cc4d9800240018000), (unpackWindows 9 3 5 0x2e79cae6e5cc0074f2b0396022c0020000), c1145t⟩
theorem c1145tlll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlll.values = true := by
  decide +kernel
theorem c1145tllr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tllr.values = true := by
  decide +kernel
theorem c1145tll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953851568) c1145tlll c1145tllr (by decide +kernel) c1145tlll_closed c1145tllr_closed
theorem c1145tlrl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlrl.values = true := by
  decide +kernel
theorem c1145tlrr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlrr.values = true := by
  decide +kernel
theorem c1145tlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953850925) c1145tlrl c1145tlrr (by decide +kernel) c1145tlrl_closed c1145tlrr_closed
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1145tll c1145tlr (by decide +kernel) c1145tll_closed c1145tlr_closed
theorem c1145trll_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trll.values = true := by
  decide +kernel
theorem c1145trlr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trlr.values = true := by
  decide +kernel
theorem c1145trl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1145trll c1145trlr (by decide +kernel) c1145trll_closed c1145trlr_closed
theorem c1145trrl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trrl.values = true := by
  decide +kernel
theorem c1145trrr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trrr.values = true := by
  decide +kernel
theorem c1145trr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974052134103) c1145trrl c1145trrr (by decide +kernel) c1145trrl_closed c1145trrr_closed
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 597939979395) c1145trl c1145trr (by decide +kernel) c1145trl_closed c1145trr_closed
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2720284650317) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 16450296677
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304f0c13f007f00103007fc0100cf0003cf00f00330000c3c030f0cc3c33c
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333c0fc30f20c0cb3032cc3cbc30d0c337fcc103304fcc100c3730cd
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 17730296677
noncomputable def c1147tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b31c440075ab65c4001d6d597100000003201001d6ada2c00075b568b000000000600002000058c001c04da2c000701365c4
noncomputable def c1147tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ab45ce40006acc73900009b45ce400056d1739001d6ad98b40075b5662d5cf20026c7733c8009b1d000804d98b400056cc739
noncomputable def c1147tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656303901) c1147tlll c1147tllr
noncomputable def c1147tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cf29b6ad3573cead5b4dccf3ab56d340e5a6dab4d5cf35b56d3733cd6d5b4d5cf29b56d3733ca6d5b4d03975b56d340e5ead5b4d
noncomputable def c1147tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cb9dab6d65ccf3ab6ad35cb98136d659e6604db5940e5eadab4d03975b6ad3573cd6dab4dccf35b6ad3573ceadab4d
noncomputable def c1147tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520974400333) c1147tlrl c1147tlrr
noncomputable def c1147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61646658381) c1147tll c1147tlr
noncomputable def c1147trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cf29b5676973c80099daccf200267680e5a6d59da5cf20000e0b33c800038272e76d5b596799db56d6501160000e080e580099da
noncomputable def c1147trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3975b6a7680e5a6da9da5cf29b6a76b33ca6da9da0397ab5676973cead59da03975b5676973cd6d59daccf35b5676b33cead59da
noncomputable def c1147trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3520974379482) c1147trll c1147trlr
noncomputable def c1147trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9e6604db35dcb98000ca79e66000329dcb98136cd7ccf3ab6a7688b38000483ccf35b6a7680e5eada9da5cf3ab6a76a7938000483
noncomputable def c1147trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2799db56aeb72e76adabae799dab6aeb72e76d5abadcb98136aeb9e676adb35dcb9db56cd79e676d5b35e7998136aeb
noncomputable def c1147trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974035246295) c1147trrl c1147trrr
noncomputable def c1147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1596879383002) c1147trl c1147trr
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721359555941) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ab6ab6d26dab6ad6ad809b6ad5adaa9b540048000), (unpackWindows 9 3 5 0x66795cf33ccdcb9800e0396022c0020000), c1147t⟩
theorem c1147tlll_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tlll.values = true := by
  decide +kernel
theorem c1147tllr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tllr.values = true := by
  decide +kernel
theorem c1147tll_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656303901) c1147tlll c1147tllr (by decide +kernel) c1147tlll_closed c1147tllr_closed
theorem c1147tlrl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tlrl.values = true := by
  decide +kernel
theorem c1147tlrr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tlrr.values = true := by
  decide +kernel
theorem c1147tlr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520974400333) c1147tlrl c1147tlrr (by decide +kernel) c1147tlrl_closed c1147tlrr_closed
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61646658381) c1147tll c1147tlr (by decide +kernel) c1147tll_closed c1147tlr_closed
theorem c1147trll_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trll.values = true := by
  decide +kernel
theorem c1147trlr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trlr.values = true := by
  decide +kernel
theorem c1147trl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3520974379482) c1147trll c1147trlr (by decide +kernel) c1147trll_closed c1147trlr_closed
theorem c1147trrl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trrl.values = true := by
  decide +kernel
theorem c1147trrr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trrr.values = true := by
  decide +kernel
theorem c1147trr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974035246295) c1147trrl c1147trrr (by decide +kernel) c1147trrl_closed c1147trrr_closed
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1596879383002) c1147trl c1147trr (by decide +kernel) c1147trl_closed c1147trr_closed
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721359555941) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 19010296677
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd3c37c0d0c37f0d0034001030403c00c03300cf0c0d
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ff3cfff3fcfcff2f0ccf32ff34c3233cbf33
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 22850296677
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c830d3334fcd0cf000100c033000f00c1
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcfffccfcf333c8ff2f0cfff3
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 1093504677
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3040fc030403c00c303003c303c
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc30ecc38c320f073c13334c0e
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1096704677
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c830e030403000f0ccd
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1103104677
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf070c133040fc00c003cc0f00c1
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf033f0cc30e3334c32303b30e
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 1109504677
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320f0c83ccd0cf343fcd030f000c1000c00c30000f030cd
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330fcc8030e03c38f333
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 1119104677
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c320ccc833cd0ff3430320030430cd000c0003c030f03ccd
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf3030ccfc3300c380f0e3c0ccf333
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 1128704677
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ef0ccccd30c833e03070c100c003cc0f0cc1
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 1141504677
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333e3c0cc303e0c334303200cf80cfc00304003c000c00cf0003f003c1
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 3650312677
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f30cbc33030403000f0ccd
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 4930312677
noncomputable def c1158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3073cc1333040cc1c3307ccc100304c33cf0cf0033c000c0003cc0cf300c1
noncomputable def c1158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c800f2300c83ccdcf337c032333340ccdc333430cd30337c0cdcc337cccd
noncomputable def c1158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c1158tll c1158tlr
noncomputable def c1158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf0333cc0cc3cf2cf3c8f033333c80cf2c33c830f2303cbc0f2cc3cbccf2
noncomputable def c1158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc3cf30ff0c3f030f30c3c330f3c03c300fcc03f3333f0ccc33333cccc030f
noncomputable def c1158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c1158trl c1158trr
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1158t⟩
theorem c1158tll_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tll.values = true := by
  decide +kernel
theorem c1158tlr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tlr.values = true := by
  decide +kernel
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c1158tll c1158tlr (by decide +kernel) c1158tll_closed c1158tlr_closed
theorem c1158trl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trl.values = true := by
  decide +kernel
theorem c1158trr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158trr.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c1158trl c1158trr (by decide +kernel) c1158trl_closed c1158trr_closed
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 8770312677
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3230cbc323f34ccdf337fcdfcf033c3cf0c3c00c003cf0f00c1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3fc0f0c3ff0ff3cfc33fcccff233cbcf2ffcbff3
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
