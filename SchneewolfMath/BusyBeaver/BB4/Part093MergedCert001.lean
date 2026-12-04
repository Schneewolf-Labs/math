import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1160M : Machine 4 := unpackMachine4 10050312677
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f323c34ccd3f34001030403c00c03300cf0c0d
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f0c3ff0ff3cfff33fcbc33fccc00f
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 12610312677
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff200ccc323cc8cf20304ccd00c003c0cf0fcd
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f003cc0ffccfcf3ffcfc0f
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 16450312677
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcccd30cbc3303070c100c003cc0f0cc1
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 17730312677
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcf2f0cc33ff0cbccd30c80c100c003c3334cf2
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 19010312677
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c323f37fcd3cc8ccdf33433c00c003c03043cd
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcfcff3ffcccf30ccff33f3cfc3f
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 22850312677
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23f34c323cc80c100c003c0cf0ccd
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 1093568677
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0cf0c133f4c320ff33fc00c003cc0f00c1
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1096768677
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c3073fcc3f03fcc004ff000f03f000c0cf0cfc00fc
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bc3330c8c0e3338cfd0ff703dcf04fc1c3f73fd
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 1099968677
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f4fc103f43c103070c1cf043fc03f30fc3fc00300fc33f000f33fc
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccfce30cc3cec338ccecf38c0e003b00ec0c83fdcff403230c80ce
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 1112768677
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc003f00cfc00ff0003c000c000f0033c00c3c
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffd0c3f43cfd0cff4033d00f04003d030f40f3d
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0cc383f0e0c338300e0f0c833320fcc83c0e
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff33c3ccfcf33cfccf3330ff38f0333f0ccff33
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 1115968677
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33330f338f03300c383032030c830ce0c3f400c103f04003c000c003f000ff00cfd
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 1125568677
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0cbcfd30c8cfe0304ffcfff3c3c00c003c0ff0cfd
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 1128768677
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0043fccff0ffcc0f0cfc00c303000f3cfc
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ccc32f0f8cfef0f4cfdc304cc1f307cfd
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 1131968677
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0f8c32f0c8cfe33f7ffc03043fc00c003c3ff3cfd
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 1141568677
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3233f80c100c003c0ff0cfd
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 1144768677
noncomputable def c1175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333f8ffe30c8cfd0ff4c3e0f043fc030403c00c03f003f00fd
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  decide +kernel
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 1093576677
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133043fccff00c1c0f00fc00c303000f30fc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0e3338fce0ff73fdcf04fc133f4c32
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 1096776677
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c1c0040c1c3070fc0ff303c00c003c03f33fc
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcef0ccc323038cce33f43fd3f0703dc3f73fd
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 1099976677
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdc3f4cfd3f043c1cf040fd03043fccff00fc00c003cc3f30c1
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 1115976677
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f430fd0030403c103f040cfc00ff00c3c000c0003c003f00ffc
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc83032030c83c3203ff43ffd0f3f403fd0cff40032
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ce0ff383f0e0c3383cce00c38330e0c0380c0e0f0380f0e
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf30ccccf3333c0cc3c333f0cc3f33
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 1125576677
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfff00c10f040fcf3f003c00c3c30f0f03fc
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef0cccfef3f8ffef0c8c3e3ff7ffd30cbc3e
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 1128776677
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3043c1c307c010304cc10ff00fcc3f003c00c3030c0f33fc
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330fbffd30c8cfecff7cfd0ff7c3d3f07fc133f4ffd
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 1131976677
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd0ff00c100c003c03f03c1
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3e30cbc3230f8cfe
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 1141576677
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3e0ff4c3233f80c10f040fc00c003c0ff0cfd
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 1144776677
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330f83fd30c8cfe03f40c10f040fc00c003c0ff0cfd
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 1093584677
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3bc333038cfd30c83cec3040fc030403c00c3030c0f0cc1
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 1125584677
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8c32f0f8ffe33f7cfc030403c00c3c3033f3cfd
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 1128784677
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c83fe030403000f0cfd
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 1131984677
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8cfef3f8ffef0cbcfd30c80c100c003c33f7c3e
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 1141584677
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3333f8c3230f83fe0f043fc030403c00c03f003f0cfd
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 6210392677
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc33003c0cf33f4c3200c003c0304033
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 8770392677
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fff4c32f3f40c133f4ffd3cf3c3c0cf003c00c033030f3f3c
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffc3fff3f03fccffccfff2f0cfcf2fcc8cf23fcbcf3
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 12610392677
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc333cc8cf23fc8cfd3ff433c00c003c0304c32
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfff3cf0ffc3fccf003cc0ffccfcf3ffcfc0f
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 16450392677
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff30cbc33030403000f0cfd
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 19010392677
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffcfd30c80c100c003c33f7c33
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 1160768677
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c1c3f03fccff0ff000f03f000c0cf0cfc00fc
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bc3330c8c0e333b0fd0ff4fc10f073c1c0f73fd
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 2453440677
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ccf0f3cfcf303c00c303000f033c
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f333bccef0cccf23307cc130cbcf2
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 3733440677
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fccef0cfcf230c8cf233380c1fcf3001ccf003000f033c3cf30c1
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 6293440677
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0ff33bcf2333b03330cbf3c030433c00c003c3cf0cf2
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 8853440677
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fccef0cfcf2f0c8cf233380c13cf3f3cf0f003000f0c3c0cf0c32
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 11413440677
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc0e333bc330304c3200c003c0cf0cf2
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 12693440677
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc333338033003cc3203c833c00c003c0304cf2
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 16533440677
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304f3cfcf3c01c0f033c00c303000f333c
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cccf23307cc130cbcf2
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 17813440677
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3338cf2f3cbcce30cbf3c030433c00c003c3cf3c32
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 19093440677
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccce33cbcf2f33bf3c030433c00c003c3cf0c32
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 21653440677
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc3cf3f3c33f3c3c00c003c30f033c
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bccef0cfcf230cbc3233cbc0e
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 24213440677
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33c8ccef0cc0c100c003c0cf0c32
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 25493440677
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80c100c003c0cf0c32
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 1176648677
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bc330c34c3230380c10f0403c00c00f003f000d
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 1176656677
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cce030403000f030d
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 1176688677
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33320fcc80f0d0c0c83c32030f000c1000c00c30000f0030d
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330f33833ce0ff38f333
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 1176704677
noncomputable def c1211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf040cfc00c0400c1000f00c3c000c000f0033c000fc
noncomputable def c1211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0383c320ccc83f32000c8303203034030d03c340c32
noncomputable def c1211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1211tll c1211tlr
noncomputable def c1211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc33ce0ff3830330c3380cce0cc383f0e003383cce
noncomputable def c1211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff33c3ccfcf33cfcc3f333f0cc33333ccccff33
noncomputable def c1211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1211trl c1211trr
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1211t⟩
theorem c1211tll_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tll.values = true := by
  decide +kernel
theorem c1211tlr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tlr.values = true := by
  decide +kernel
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1211tll c1211tlr (by decide +kernel) c1211tll_closed c1211tlr_closed
theorem c1211trl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211trl.values = true := by
  decide +kernel
theorem c1211trr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211trr.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1211trl c1211trr (by decide +kernel) c1211trl_closed c1211trr_closed
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 1176728677
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433df3f00c130f403cf0f0cf000c3c30f3c0cfc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bc33f0cbc0e3338ffdfff7cfdfcf4cfd0ff4c32
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 1176736677
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef0cc33dccf4c3203070c100c003cc0f0cc1
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 1176752677
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf430103043c100f00fc00c00f00fc03fc
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc33f0cccf333383ce30c8c0e0338fce
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 1176768677
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc830320f0c8033d000f40c3d03cf400c1003f00cfc000f00030003c00cf0030f003c1
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ffccfcf33cfccff333f0ccf3333c3cc3fce0f33833ce0fc38300e0f038330e0c338f033
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 3743040677
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f333bc33030403000f0c32
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 8863040677
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff233cbcf23cc8c32f0cbf32fcf033c3cf0c3c00c003cf0f00c1
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3fc0f0c3ff0ff3cfc33fcccfce333bcceff3bff3
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 16543040677
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfcc32333bc3303070c100c003cc0f0cc1
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 21663040677
noncomputable def c1219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff033c00c00f000f00fc
noncomputable def c1219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c38c0ef038cf20f04c323cc8ff2
noncomputable def c1219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1219tll c1219tlr
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffff3fccfcf3ff38ccef338fcef0cc03f
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219tll_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tll.values = true := by
  decide +kernel
theorem c1219tlr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tlr.values = true := by
  decide +kernel
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1219tll c1219tlr (by decide +kernel) c1219tll_closed c1219tlr_closed
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 1192776677
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1f3043c1c307c010304cc10ff00fcc3f003c00c3030c0f33fc
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3333f8c3230fbcfe3ff43fdcff4cfdff07c3df3f7ffd
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 1205440677
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cfe0ff003000f00c1
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 1208648677
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3230f8cfe03040cd00c003c03f03cd
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 1208656677
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3cd30c8cfe030400d00c003c00040cd
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 1208664677
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef0ccc3e30c803e03f83c103340fc00c003c03043cd
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 1208696677
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfe3ff8c3203343cd30f80c10ff030100f003003c03f003f03c1
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 1208704677
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf343c103343fc00c003c03f00c1
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfc3333cc3fe0cc8c3e33f8ffe
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 1208728677
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f4cfc00c003cf0f3cfc
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc323ff7ffd30cbc3e
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 1208736677
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f70c13307cc1c0f3c0100c303000f00c1
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330c8cfef3f8ffdf3f43fdcff7ffd
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 1208744677
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3330c8cfe030403000f03fd
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 1208768677
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330f83fd30c8cfe0f043fc030403c00c03f003f00fd
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 1208776677
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3e0ff4c3233f80c10f040fc00c003c0ff00fd
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 15291840677
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20304c32f0cbcfc00c003cf0f3ffc
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 8895040677
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf2f0c80c130c8f323cf3c3c0cf003c00c033030f3f3c
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffc3fff3f03fccffccfffef0cfcfeffc8cfe3ffbcf3
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 10175040677
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc33033ccfe30c8c3e3ff80c10ff030100f003003c03f003f03c1
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 15295040677
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80c130c8cfc00c003cf0f3cfc
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfef0cfcff
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 21695040677
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8c3e33fbc330f043fc030403c00c03f003f0c32
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 22975040677
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfef0cc0c10f040fc00c003c0ff0c32
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 3778272677
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3200cf00d03343cd03070c100c003c000400d
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cf333c3cfcfccff303cf0f30fcc00f
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 3778288677
noncomputable def c1239tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc0cc3c3303ccc33030000c300300c0c00330
noncomputable def c1239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330700c1f0307c00100cf3033cf0cf000c1
noncomputable def c1239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196668) c1239tll c1239tlr
noncomputable def c1239trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032f03343ccdcf33400cdf3304fcc13003700cd
noncomputable def c1239trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cf30f0c33cf033cc3c83cf2cf3c8f00f
noncomputable def c1239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1239trl c1239trr
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fcc00), c1239t⟩
theorem c1239tll_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tll.values = true := by
  decide +kernel
theorem c1239tlr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tlr.values = true := by
  decide +kernel
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196668) c1239tll c1239tlr (by decide +kernel) c1239tll_closed c1239tlr_closed
theorem c1239trl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trl.values = true := by
  decide +kernel
theorem c1239trr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trr.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1239trl c1239trr (by decide +kernel) c1239trl_closed c1239trr_closed
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 8898240677
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fcf2f0c8cf2f0cc0c13cf3f3cf0f003000f0c3c0cf0c32
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 10178256677
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30cbc33030403000f030d
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 10178272677
noncomputable def c1242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0cc0f30fcc30d00c003c0304c32
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  decide +kernel
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 10178288677
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8f0d30c8f320304c0d00c003c0cf030d
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 10178296677
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f32303430d3c34001030403c00c03300cf000d
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff33fcbc33fccfc0f
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 10178312677
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c320c34f0d3cc8001030403c00c03300cf0c0d
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33c3f3ffcc0f3f0cff33f3cc00f
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 10178336677
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333c33dccf4c3203070c100c003cc0f0cc1
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 10178344677
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fcf2f0c8cf2f0cff3d0cf4f3d30f403000f00c1f0f4c32
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 10178384677
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf033003c80cf20ccc830320f0c83f3200cf4003d030f40c3c000c0003c003040f3d
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c330f0fc3c3ccf0c03cf3f33ffccf0f33ccccff333f3cc3c0f
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 10178392677
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c0cf300fcc0ff300cf43032000c0003c00304f033
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 11464640677
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0c3bc33030403000f0c32
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 11477440677
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc38cf23fc8c0e0304c3200c003c0cf0f32
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfffcfc0ff0cff33f3cff0f
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 11496640677
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333cc320cfb33e03070c100c003cc0f0cc1
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 11509440677
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff230f8f320f04c3233c80fc0ff003c00c00f00cf00c1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33ff33f3ccffe3cf8cfef0cfff3
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 16578272677
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd3307cc1f034c01030403c00c3030c0f30c1
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3fff3cf03fc0cfc3333cccff
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 21701440677
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3333ff0c130c8cce0ff33fc00c003cc0f00c1
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 21707840677
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc133f0700c130ff000c103f04003c00ff303f0000c003f030fc303fc
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3ff30ff3c0cc00ffc03fc30cecc3383032cff070032300383033
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 21717440677
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff033c3cf0c3c00c003cf0f3f3c
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffccef0cfc3ff3cbc0e30cbc3233c8cce
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 21723840677
noncomputable def c1258tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f03fc3ff033c00c03f000f00fc
noncomputable def c1258tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef038cf200c8c323cc8ff2
noncomputable def c1258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1258tll c1258tlr
noncomputable def c1258trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333cccfcefc38ccef33bfce
noncomputable def c1258trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c1258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1258trl c1258trr
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tll_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tll.values = true := by
  decide +kernel
theorem c1258tlr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tlr.values = true := by
  decide +kernel
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1258tll c1258tlr (by decide +kernel) c1258tll_closed c1258tlr_closed
theorem c1258trl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258trl.values = true := by
  decide +kernel
theorem c1258trr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258trr.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1258trl c1258trr (by decide +kernel) c1258trl_closed c1258trr_closed
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 21727040677
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f03fc3ff033c00c00f000f00fc
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3bc0e3c38ff230c8f3233c8c0e
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1259tll c1259tlr
noncomputable def c1259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3ffcfc33f338fceff3bf33
noncomputable def c1259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259trl.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259trr.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 21733440677
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3233fbc330304ffcfff3c3c00c003c0ff0c32
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 21739840677
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3fbc3e33fbc3330cbffc03043fc00c003c3ff3c32
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 21743040677
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffcfef0f8cfef0cc0c13ff3ffcf3f003000f0cfc0ff0c32
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 21749440677
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fccfef0cc0c100c003c0ff0c32
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 21755840677
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff8ffef0ccc320fc83fc00c003c0304cfe
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 21759040677
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff03fccff3ff8c3e33fbc330f043fc030403c00c03f003f0c32
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 22978256677
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3cd30cbc33030400d00c003c00040cd
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 22978288677
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c83cd3f34c320cf00c100c033000f0ccd
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 22978312677
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbc3330c8f3233c8ccd0f3433c00c003c0304fcd
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffff3f0ffcf3fccc0f30fcc33f
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 22978336677
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f70c13307cc1c0f3c0100c303000f00c1
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30cbc3333fcffdf3f43fdcff7ffd
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 22978352677
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30cbc33030403000f03fd
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 22978384677
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcbc3333fc3fd00c003c0304c32
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 22978392677
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc330fcc3fd00c003c0304c32
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 24277440677
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f38f3233c8ff20cf00c100c033000f0c32
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffffcfc3ff0cff33f3cff3f
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 24309440677
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccff0ff8c3e33f8ffe0f043fc030403c00c03f003f0c32
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 76232677
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f043c1cf040c10ff33fcc3040fccfc003c33c003003c30f00fc30fc
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0f3ce33383ce3f380cec038c0e30cb3cd00cb032003b0ce
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 140232677
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cdcf04fc1c3073fc03043c1c3f003c03f30f000c00f033c03fc
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f303cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 204232677
noncomputable def c1277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0ff000f0cf000c00f0c3c03f0
noncomputable def c1277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdcf04fc10f370c10ff33fc03043c1
noncomputable def c1277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1277tll c1277tlr
noncomputable def c1277trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ecfc800ec03b0f2c0c8c3203c83f2
noncomputable def c1277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f3cec338cce0f38fce
noncomputable def c1277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1277trl c1277trr
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1277t⟩
theorem c1277tll_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tll.values = true := by
  decide +kernel
theorem c1277tlr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tlr.values = true := by
  decide +kernel
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1277tll c1277tlr (by decide +kernel) c1277tll_closed c1277tlr_closed
theorem c1277trl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277trl.values = true := by
  decide +kernel
theorem c1277trr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277trr.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1277trl c1277trr (by decide +kernel) c1277trl_closed c1277trr_closed
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 396232677
noncomputable def c1278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cccf003ccfc0ff0c0f30f033c0c3000c303003c03f0
noncomputable def c1278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf340cdcf04fc1c3370c133073fcc3f03fc03043c1
noncomputable def c1278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1278tll c1278tlr
noncomputable def c1278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xec03b3f233c83f23fc8f3203c8332c0c8c32cccb0f2
noncomputable def c1278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03cf38fce0c0f0ce3338f0e0c3b30e03383ce
noncomputable def c1278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1278trl c1278trr
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1278t⟩
theorem c1278tll_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tll.values = true := by
  decide +kernel
theorem c1278tlr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tlr.values = true := by
  decide +kernel
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1278tll c1278tlr (by decide +kernel) c1278tll_closed c1278tlr_closed
theorem c1278trl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278trl.values = true := by
  decide +kernel
theorem c1278trr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278trr.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1278trl c1278trr (by decide +kernel) c1278trl_closed c1278trr_closed
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 460232677
noncomputable def c1279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc0cf333c00f33f03fc303c33c00f0c3c033000c3030ccc03f0
noncomputable def c1279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0343cd3f043c1cf0400dc304c0103040010ff33fcc004cc1
noncomputable def c1279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1279tll c1279tlr
noncomputable def c1279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e003b00ecfc8cf20fc8ff203cb3323cc8c3200cb0320ccb0f2
noncomputable def c1279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300c003c00c303cf38cce0f380cecc38f0ec338fce
noncomputable def c1279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1279trl c1279trr
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1279t⟩
theorem c1279tll_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tll.values = true := by
  decide +kernel
theorem c1279tlr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tlr.values = true := by
  decide +kernel
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1279tll c1279tlr (by decide +kernel) c1279tll_closed c1279tlr_closed
theorem c1279trl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279trl.values = true := by
  decide +kernel
theorem c1279trr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279trr.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1279trl c1279trr (by decide +kernel) c1279trl_closed c1279trr_closed
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 524232677
noncomputable def c1280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff000f033c33c03f000c00f0c3c33f0
noncomputable def c1280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c83cdcf340320f073c1cff00c1c304fc1
noncomputable def c1280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1280tll c1280tlr
noncomputable def c1280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b3f23fc800ec3c8cf2ccc8f3203c83f2
noncomputable def c1280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f3ce3f38303c338ccecc38f0e03383ce
noncomputable def c1280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1280trl c1280trr
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1280t⟩
theorem c1280tll_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tll.values = true := by
  decide +kernel
theorem c1280tlr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tlr.values = true := by
  decide +kernel
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1280tll c1280tlr (by decide +kernel) c1280tll_closed c1280tlr_closed
theorem c1280trl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trl.values = true := by
  decide +kernel
theorem c1280trr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280trr.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1280trl c1280trr (by decide +kernel) c1280trl_closed c1280trr_closed
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 588232677
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f34c032033f000c100f34003c030f03cf0000c030f00ffc000fc
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c0f030f0383f0e0000cc3f233fc8cf32330c83c320fcc8300e
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 2) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 716232677
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccc3cdc0c8c3200f00fc00c0cf03fc00c1
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 780232677
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1fcf07c0fc0030433c1000f000fc000c030f0cc3c0c0fc
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccc0f330fccf3f330c0c8300e30f37c3cd300cb300e
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 844232677
noncomputable def c1284tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff3cffcc03f00ffcc3ff330f0000f300f0000c000f00c3c000fc
noncomputable def c1284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f3703c130f07c3c10030700c1cfff0fffcffff003c1
noncomputable def c1284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1284tll c1284tlr
noncomputable def c1284trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033bc0cefcfcb000e0c03833f2ccfc8c032f0f3400320c0c8f3f2
noncomputable def c1284trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccfcf330fccf3f3303ccf0f33ccf38f3cefcf38cf33
noncomputable def c1284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1284trl c1284trr
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1284t⟩
theorem c1284tll_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tll.values = true := by
  decide +kernel
theorem c1284tlr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tlr.values = true := by
  decide +kernel
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1284tll c1284tlr (by decide +kernel) c1284tll_closed c1284tlr_closed
theorem c1284trl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trl.values = true := by
  decide +kernel
theorem c1284trr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284trr.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1284trl c1284trr (by decide +kernel) c1284trl_closed c1284trr_closed
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 1036232677
noncomputable def c1285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff000f033c33c03f000c00f0c3c33f0
noncomputable def c1285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c83cdcf340320f073c1cff00c1c304fc1
noncomputable def c1285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1285tll c1285tlr
noncomputable def c1285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b3f23fc800ec3c8cf2ccc8f3203c83f2
noncomputable def c1285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338ccecc38f0e03383ce
noncomputable def c1285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1285trl c1285trr
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1285t⟩
theorem c1285tll_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tll.values = true := by
  decide +kernel
theorem c1285tlr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tlr.values = true := by
  decide +kernel
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1285tll c1285tlr (by decide +kernel) c1285tll_closed c1285tlr_closed
theorem c1285trl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285trl.values = true := by
  decide +kernel
theorem c1285trr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285trr.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1285trl c1285trr (by decide +kernel) c1285trl_closed c1285trr_closed
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 1100232677
noncomputable def c1286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcc3f033c00f303cccf03f0cfc30f000c00f033c0ff0
noncomputable def c1286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3403203370cd0f343c1cf070c1cff00c13304fc1
noncomputable def c1286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1286tll c1286tlr
noncomputable def c1286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e0fcb3f23fc80f2c3cb33230c83323cc8cf2
noncomputable def c1286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf33cf38fce0ccf0ce3338f0e0c3b30e03383ce
noncomputable def c1286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1286trl c1286trr
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1286t⟩
theorem c1286tll_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tll.values = true := by
  decide +kernel
theorem c1286tlr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tlr.values = true := by
  decide +kernel
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1286tll c1286tlr (by decide +kernel) c1286tll_closed c1286tlr_closed
theorem c1286trl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286trl.values = true := by
  decide +kernel
theorem c1286trr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286trr.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1286trl c1286trr (by decide +kernel) c1286trl_closed c1286trr_closed
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 1164232677
noncomputable def c1287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff000f033c33c03f000c00f0c3c33f0
noncomputable def c1287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c83cdcf340320f073c1cff00c1c304fc1
noncomputable def c1287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1287tll c1287tlr
noncomputable def c1287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b3f23fc800ec3c8cf2ccc8f3203c83f2
noncomputable def c1287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338ccecc38f0e03383ce
noncomputable def c1287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1287trl c1287trr
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1287t⟩
theorem c1287tll_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tll.values = true := by
  decide +kernel
theorem c1287tlr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tlr.values = true := by
  decide +kernel
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1287tll c1287tlr (by decide +kernel) c1287tll_closed c1287tlr_closed
theorem c1287trl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trl.values = true := by
  decide +kernel
theorem c1287trr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287trr.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1287trl c1287trr (by decide +kernel) c1287trl_closed c1287trr_closed
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 1228232677
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0f330c0c8300e033cc00c100f34003c000c030f0003f0c032
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 2) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 76312677
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdcf04fc1c3073fc03043c1c3f003c03f30f000c00f033c03fc
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 140312677
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0c3fdc0c8c3203f00c100c0cf000f00fd
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 204312677
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdcf04fc1c3073fc03043c1c3f003c03f30f000c00f033c03fc
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 396312677
noncomputable def c1292tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303c0cf0ff00fc33f000f00f0c3c333000c03303cc0cf0
noncomputable def c1292tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff4fc10f073c103f40c1c3043fc03f30fccff0cc1
noncomputable def c1292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1292tll c1292tlr
noncomputable def c1292trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff200383f2c3c8cf2cfcb3323cc8c3200cb0320cc80f2
noncomputable def c1292trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0cfce0f3b3ce0f0c0cec33b30e303830e3c38cce
noncomputable def c1292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1292trl c1292trr
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1292t⟩
theorem c1292tll_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tll.values = true := by
  decide +kernel
theorem c1292tlr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tlr.values = true := by
  decide +kernel
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1292tll c1292tlr (by decide +kernel) c1292tll_closed c1292tlr_closed
theorem c1292trl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292trl.values = true := by
  decide +kernel
theorem c1292trr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292trr.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1292trl c1292trr (by decide +kernel) c1292trl_closed c1292trr_closed
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 460312677
noncomputable def c1293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff00fc00f033cc3f03f0cfc30f000c00f033c0ff0
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c83fd0cf733dcff43c1cf040c1cc04f01c304fc1
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1293tll c1293tlr
noncomputable def c1293trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0c3800ecfc8ff2c03b0f233c8f320ccb33203c83f2
noncomputable def c1293trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0c3cecf3b0ce3c380ce3338fce
noncomputable def c1293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1293trl c1293trr
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1293t⟩
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tll.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tlr.values = true := by
  decide +kernel
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293trl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293trl.values = true := by
  decide +kernel
theorem c1293trr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293trr.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1293trl c1293trr (by decide +kernel) c1293trl_closed c1293trr_closed
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 524312677
noncomputable def c1294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0ff000f033c33c03f000c00f0c3c33f0
noncomputable def c1294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c83fdcff40320f073c1cff00c1c304fc1
noncomputable def c1294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1294tll c1294tlr
noncomputable def c1294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e303b3f23fc800ec3c8cf2ccc8f3203c83f2
noncomputable def c1294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f3ce3f383c3c338ccecc38f0e03383ce
noncomputable def c1294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1294trl c1294trr
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1294t⟩
theorem c1294tll_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tll.values = true := by
  decide +kernel
theorem c1294tlr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tlr.values = true := by
  decide +kernel
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1294tll c1294tlr (by decide +kernel) c1294tll_closed c1294tlr_closed
theorem c1294trl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294trl.values = true := by
  decide +kernel
theorem c1294trr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294trr.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1294trl c1294trr (by decide +kernel) c1294trl_closed c1294trr_closed
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 588312677
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0320c0c803fd033f000c103ff4003c030f03cf0000c030f00ffc000fc
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0fc30fc3800030300ccff20c0383f320f0c8cf3230fc83c0e
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 716312677
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf07f3c10cff3f3fc00304003c003f030f0000c3c0f0cc3c3c0fc
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff33c33bf0ce03fcfc00e0c038c032f0ff700320c0cb300e
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 2) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 844312677
noncomputable def c1297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1000f000fcc03f030f0000c000f0c03c330f0
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff703fd30ff7c3c100f0703c130f0403fd
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1297tll c1297tlr
noncomputable def c1297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cef033833ceccf38300e300c83032c0038c0ce
noncomputable def c1297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1297t⟩
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tll.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlr.values = true := by
  decide +kernel
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trl.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trr.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 1036312677
noncomputable def c1298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f03fc0cf000c00f0c3c03f0
noncomputable def c1298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c1c3f03fccff30c1
noncomputable def c1298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1298tll c1298tlr
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf3ce33383ce3f380cec038c0e30cb3fd00cb032003b0ce
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1298t⟩
theorem c1298tll_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tll.values = true := by
  decide +kernel
theorem c1298tlr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tlr.values = true := by
  decide +kernel
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1298tll c1298tlr (by decide +kernel) c1298tll_closed c1298tlr_closed
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 1100312677
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdcf04fc1c3073fc03043c1c3f003c03f30f000c00f033c03fc
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 1164312677
noncomputable def c1300tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc0ff000f0cf000c00f0c3c03f0
noncomputable def c1300tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff73c13f070c10ff33fc03043c1
noncomputable def c1300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1300tll c1300tlr
noncomputable def c1300trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e3fc800ec0383f200cb03230cb3f2
noncomputable def c1300trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3cec338cce0f38fce
noncomputable def c1300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1300trl c1300trr
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1300t⟩
theorem c1300tll_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tll.values = true := by
  decide +kernel
theorem c1300tlr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tlr.values = true := by
  decide +kernel
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1300tll c1300tlr (by decide +kernel) c1300tll_closed c1300tlr_closed
theorem c1300trl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300trl.values = true := by
  decide +kernel
theorem c1300trr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300trr.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1300trl c1300trr (by decide +kernel) c1300trl_closed c1300trr_closed
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 1228312677
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03230c8c0e03f00c100c0cf000f03fd
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 207360677
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300330c8c0e3f043c1cf0403203040fcc3f30f000c00f000f30c1
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 399416677
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0030f040cd30c80fc0c040f000c0c3000f00c1
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 399424677
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1003f00cfc003040cf0000c030300ccc0003c
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330cc0033030c300e03334303200cc8330e
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 399432677
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3340ccd003f00cfc003043330000f00c30000c030300f0c00c3c
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c33330ccc0300c0cc3030f038330e0f0c833320c038c003
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 399496677
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd30c8c0e03f00c100c0c3000f03c1
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 527360677
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c8c0e03f003000f00c1
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 4431360677
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f30c8c0ec00c0c10f0403c00c00f003f0032
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 8271360677
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf303b003300c0c100c003c03f0c32
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 9551360677
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0ec00cc0300040c100c003c03f0c32
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 10831360677
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c00f30c8c0ec00c0c10f0403c00c00f003f0032
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1312M : Machine 4 := unpackMachine4 21071360677
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc32303b00303f00c100c00f000f03c1
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 22351360677
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0c100c003c03f0c32
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 23631360677
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83c130c80f203f03fc00c03f000f00c1
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0033038cce3f38c03
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 719416677
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c334c323038fc1c3043c1cf040cd
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 719424677
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304c0cd0f3f0ccfcf33f33cfccc3f000fc0c3f0003c000c33030cc0f00cfc
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3300cf330e3cc3bc0333c038f3320c03833320c0c8f032cccc8330e
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 719496677
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303330c8c0e03f73c13f070fdc3070fc030403c00c0c3003f03c1
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 719512677
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c133f3cfc03040fc00c0c3000f30fc
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfc0ec3f4c32303b033
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 1039368677
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f34c3230380fc00c0cf000f00c1
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 1039376677
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b03303343cd30c8001030403c00c0cf003f000d
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 1039424677
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1003f00cfc003043ff0000c030f0033c0003c
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fccc03330fcc300e03f34303203cc83f0e
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 1039432677
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1003f00cfc003043ff0000c030f0033c0003c
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcc0f3330fcc3f0e03f3430320c038c033
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 1039448677
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033303bc0efff43fd3ff4c32f3f00fc33f3cf000c0cf000f00c1
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 1039456677
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040fcc3f3c01f3c003c00c303033c303c
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0ccffdfff4c32f3f43fdf307c3d33f73fd
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 2447360677
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f3038c3233c8cce03043fccff00fc00c003cc3f30c1
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 3727360677
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333b03333cb0c130c8c0e00043fccff00fc00c003cc3f00c1
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 5007360677
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3043fccff00c100f00fc00c00f0c3c30fc
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3038ccec0ccc32cf04fc100c8cf2
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 10127360677
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c3f03fccff303c00c303000f00fc
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cccec0cccf2c304cc130c8c0e
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 11407360677
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03ccf23038cce0ff00c100c003c03f0c32
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 12687360677
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0e3fc8c0e03c8c323cc8cf203040fc0ff003c00c03f00cf03c1
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03f3f3003c30f3cccc33cccc0333338fcec0cf0f3
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 16527360677
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c3f03fccff303c00c303000f00fc
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccec0cccf2c304cc130c8c0e
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 17807360677
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03f3038c3233c8cce03043fccff00fc00c003cc3f30c1
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 19087360677
noncomputable def c1333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff00c1c3070fc00c003c03f03fc
noncomputable def c1333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fccce30380cec33b033
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1333t⟩
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tl.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333tr.values = true := by
  decide +kernel
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 22927360677
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccec0cccf23304c3230380c10ff33fc03f003000f303cc3f30c1
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 24207360677
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fccf23038cce0ff00c100c003c03f0c32
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 25487360677
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230383c130c8cf203f03fc00c03f000f00c1
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33cc3f30f38fcec0ccff3
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 5071360677
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3cfc0ccc0e0338cf300c80c10f0403c00c00f003f0c32
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 10191360677
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc073fcc3f03fc300703ccfc003cc3c0030c0c00f00fc00fc
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf33ccfcec0cf00f3038fc130c83c1c304cc1cf04cce
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 11471360677
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8c0e3cc8c320cc8cf203040fc0ff003c00c00f00cf03c1
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f30f3fcf00fc33f0f333cf0333338fcecccf3f3
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 15311360677
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33cfc0ec0cfcf330cbcfc03040fc00c003c33f0c0e
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 22991360677
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f073fc03070c103f30fc00c003cc0f03fc
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccf3c0ff0ff3338fce3f04c32303b033
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 24271360677
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83c130c8cf203f03fc00c03f000f00c1
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 793032677
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c1c0f00fc00c303000f30fc
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330ccc32f30400dc034c0e
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 1317832677
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0c3c3c13334c3200f00fc00c3c3003c00c1
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 2597832677
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3334c3230f80fc00c3c3000f00c1
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 3877832677
noncomputable def c1346tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26998071bb0001d1bc6ec00020071bb07266001d69269980075a4726601c6ec1c99800048c9a6600012326b98000180000000006008b980001800008000123000200075a4
noncomputable def c1346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116000e9353358003a4d0000000c8040000e37711000178ddce400746f14dc72671bc5371c9980714dc9a671bc6ec000700714dc9a6601c5372699c6f14dc
noncomputable def c1346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965424581552) c1346tll c1346tlr
noncomputable def c1346trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cd238de7180e4de379c60392000e71933480039c6039238de719334800038201160002679334de37a4d4cd238de9340e4de37a4d01120000e09335800099e
noncomputable def c1346trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x726601d18be699807462f72671bd189e699c6f4627000801d18bc0e65e378d24cd978de3480e60e378d20118000e34933600038d24cd838de34800746f4627
noncomputable def c1346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319861713350) c1346trl c1346trr
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61352409677) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1b8e378de201c40018000), (unpackWindows 9 3 5 0x4d3372660039335808b4cd207240020000), c1346t⟩
theorem c1346tll_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tll.values = true := by
  decide +kernel
theorem c1346tlr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tlr.values = true := by
  decide +kernel
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965424581552) c1346tll c1346tlr (by decide +kernel) c1346tll_closed c1346tlr_closed
theorem c1346trl_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trl.values = true := by
  decide +kernel
theorem c1346trr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346trr.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319861713350) c1346trl c1346trr (by decide +kernel) c1346trl_closed c1346trr_closed
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61352409677) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 7717832677
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0304ccdf334ffc33f3cfc0ff3ffc
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffff830f3c3fcfe3cfbf3e33f8ffe
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 8997832677
noncomputable def c1348tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72e601c56926b980715a472e6001d6926b980075a4001c01c5691cb9800048c9ae600012326b98000180000000006008b980001800008000123000200075a4
noncomputable def c1348tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb9d194bb09ae74652ec1cb98074bb09ae601d2ec00075194bb072e74bc56926b9d2f15a472e746456926b9d1915a4001d4bc56900070074bb0
noncomputable def c1348tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1964578212) c1348tlll c1348tllr
noncomputable def c1348tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ae74bd137000000032019ae7465137000752f44dc72e74bd13726b980744dc001d465137000700744dc72e74bd2ec26b9d2f4bb072e601d1371cb9d1944dc
noncomputable def c1348tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe5b28ca4d5cd6ca329357358003a4d03963a329357358e8ca4d0000ca5dce40005e977390000ca31ce40005e8c73900003a5dce40458003a4d
noncomputable def c1348tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15255313) c1348tlrl c1348tlrr
noncomputable def c1348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1966033840) c1348tll c1348tlr
noncomputable def c1348trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5cd600026780e580039c601120000e09734800038201160002679735b297a4d03977a5e9357358e97a4d5cd77a329340e58e97a4d0396ca5e935735de97a4d
noncomputable def c1348trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735b2979c603977a5e7180e58e979c65cd63a5e7180e5b2979c65cd6ca327180e5de8c9c603963a327197358e8c9c60396ca32719735de8c9c6
noncomputable def c1348trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909276614) c1348trll c1348trlr
noncomputable def c1348trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17348e978d20392ca5e3480e4de8c8d25cd37a323480e48e978d25cd23a323480e4b28c8d20392000e34973480038d203923a32349734b28c8d2
noncomputable def c1348trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb9d2f462f9ae74bd18bdcb9d19462f9ae746518bc00752f462f72e601d18be6b9807462f03937a5e349734de978d2000801d18bc007519462f
noncomputable def c1348trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594693875922) c1348trrl c1348trrr
noncomputable def c1348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595008448966) c1348trl c1348trr
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61705079373) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17a5d94b8e97a5e9465003a5e8c65183a300018000), (unpackWindows 8 3 5 0x9ae6e5cc0072e6b0396022c0020000), c1348t⟩
theorem c1348tlll_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlll.values = true := by
  decide +kernel
theorem c1348tllr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tllr.values = true := by
  decide +kernel
theorem c1348tll_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1964578212) c1348tlll c1348tllr (by decide +kernel) c1348tlll_closed c1348tllr_closed
theorem c1348tlrl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlrl.values = true := by
  decide +kernel
theorem c1348tlrr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlrr.values = true := by
  decide +kernel
theorem c1348tlr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15255313) c1348tlrl c1348tlrr (by decide +kernel) c1348tlrl_closed c1348tlrr_closed
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1966033840) c1348tll c1348tlr (by decide +kernel) c1348tll_closed c1348tlr_closed
theorem c1348trll_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trll.values = true := by
  decide +kernel
theorem c1348trlr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trlr.values = true := by
  decide +kernel
theorem c1348trl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909276614) c1348trll c1348trlr (by decide +kernel) c1348trll_closed c1348trlr_closed
theorem c1348trrl_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trrl.values = true := by
  decide +kernel
theorem c1348trrr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trrr.values = true := by
  decide +kernel
theorem c1348trr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594693875922) c1348trrl c1348trrr (by decide +kernel) c1348trrl_closed c1348trrr_closed
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595008448966) c1348trl c1348trr (by decide +kernel) c1348trl_closed c1348trr_closed
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 2) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61705079373) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 10277832677
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc1003f00cfc000f0f3f03ffc00c3c3c3c0ff30003c0fc30000c0f0303ccc0fcf0
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0fcf8030f0f0f83f320c0f8333e0f0c83032030c833cd0c3343ccd0ff343332
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 2) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 15397832677
noncomputable def c1350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f30c8cc13334c3e03040fcc3f003c00c3c30c0f30c1
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1350t⟩
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  decide +kernel
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 16677832677
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304ccd0ff0ffcfff00fc33f003c00c3c30f0f3cfc
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfccfef3f833ff3c8c3e30cbc3233cbc3e
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 20517832677
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf003cf0f033c03c3cf000c3c30fcc3ff0
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03043c13334ffc33f3cfc0ff3ffc
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1352tll c1352tlr
noncomputable def c1352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf23fcbff23ccbf32ff34c32f0c8cf2
noncomputable def c1352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cffcfe3cfbf3e33f8ffe
noncomputable def c1352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1352trl c1352trr
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352trl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trl.values = true := by
  decide +kernel
theorem c1352trr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trr.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1352trl c1352trr (by decide +kernel) c1352trl_closed c1352trr_closed
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 21797832677
noncomputable def c1353tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26b98074bb4001d46d2ed00070074bb472e6001d6926b980075a472e601d2ed1cb9800048c9ae600012326b98000180000000006008b980001800008000123000200075a4
noncomputable def c1353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x116000e9357358003a4d0000000c8040000e8d7110000da35ce400751b15dc72e746c5771cb980715dc9ae746d2ed000700715dc9ae601c57726b9d1b15dc
noncomputable def c1353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974025800628) c1353tll c1353tlr
noncomputable def c1353trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5cd63a367180e5b68d9c60396000e71973580039c603963a36719734800038201160002679735b68da4d5cd63a369340e5b68da4d01120000e09735800099e
noncomputable def c1353trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x72e746d1abe6b9d1b46af72e601d1abe6b980746af001d46d1abc0ebb68d8d25ceeda363480eb8e8d8d203ae000e34973b80038d25cee3a3634800200746af
noncomputable def c1353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594966464966) c1353trl c1353trr
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61621197389) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x28da00746d1a3a340018000), (unpackWindows 8 3 5 0x9ae6e5cc0072e6b0396022c0020000), c1353t⟩
theorem c1353tll_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tll.values = true := by
  decide +kernel
theorem c1353tlr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tlr.values = true := by
  decide +kernel
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974025800628) c1353tll c1353tlr (by decide +kernel) c1353tll_closed c1353tlr_closed
theorem c1353trl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353trl.values = true := by
  decide +kernel
theorem c1353trr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353trr.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594966464966) c1353trl c1353trr (by decide +kernel) c1353trl_closed c1353trr_closed
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61621197389) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 23077832677
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c3cf003c30f3c3cf3c03f000c3c30fcc3ff0
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340c10f04ccd0ff0ffc03f0cfcf3f3ffc
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1354tll c1354tlr
noncomputable def c1354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff230f8cf2f3c8ff23ccbf32ff34c32f0c80f2
noncomputable def c1354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3f33fbcfe3cfbf3e03f8ffe
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trl.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trr.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 1317912677
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3230f80fc00c3c3000f00c1
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 3877912677
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f4cfcf3f00c130f00fc00c3c3000f30fc
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0f80fe30cbc3230fb0fe
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 7717912677
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf003cf0f033cfcc3cf000c3c300cc3ff0
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdfff00c133f43fc03f0cfcf3f0ffc
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf23fcbff23ccbf32fff4c32f0c8cf2
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3fcfe3cfbf3e33f8ffe
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 8997912677
noncomputable def c1358tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x229880075a48a62000123000200075a47262001d690002000048c000000006008b980001808ae60000601c98800048c
noncomputable def c1358tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a635bd6ec000756f5bb072635bd6ec1c98d595bb0726201d6ec22988075bb0001d5656ec2298d595bb0
noncomputable def c1358tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879530416) c1358tlll c1358tllr
noncomputable def c1358tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3201001d5bd5371c98d6f54dc8a635bd5371c98d5954dc726201d537229880754dc001d5655372298d5954dc
noncomputable def c1358tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x392cab2b140e48eacac54c523ab2b1400032b77390000cab1ce40005eac73900003addce40005eb7739
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15386385) c1358tlrl c1358tlrr
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879528668) c1358tll c1358tlr
noncomputable def c1358trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x458003acd4c52cadeb140e4deb7ac54c537adeb153148eb7ac503937ab2b15314deacac503923adeb140e4b2b7ac5
noncomputable def c1358trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c523ab235931480038d603923ab2359315800099e01120000e093148000382011600026780e480038d6
noncomputable def c1358trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311441435341) c1358trll c1358trlr
noncomputable def c1358trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1314deb78d60392cade359314b2b78d603937ade3580e48eb78d64c52cab23580e4deac8d64c537ab23593148eb78d6
noncomputable def c1358trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a6201d58bc002007562f726201d58bdc98d6f56277263565589e298d595627001d5bd589e298d6f5627
noncomputable def c1358trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1968789031) c1358trrl c1358trrr
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61390637270) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311226120901) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17add95b8eb7adeb565403adeac65583ab00018000), (unpackWindows 9 3 5 0x453172620039315808b4c5207240020000), c1358t⟩
theorem c1358tlll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlll.values = true := by
  decide +kernel
theorem c1358tllr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tllr.values = true := by
  decide +kernel
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879530416) c1358tlll c1358tllr (by decide +kernel) c1358tlll_closed c1358tllr_closed
theorem c1358tlrl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlrl.values = true := by
  decide +kernel
theorem c1358tlrr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlrr.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15386385) c1358tlrl c1358tlrr (by decide +kernel) c1358tlrl_closed c1358tlrr_closed
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879528668) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trll.values = true := by
  decide +kernel
theorem c1358trlr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trlr.values = true := by
  decide +kernel
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311441435341) c1358trll c1358trlr (by decide +kernel) c1358trll_closed c1358trlr_closed
theorem c1358trrl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trrl.values = true := by
  decide +kernel
theorem c1358trrr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trrr.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1968789031) c1358trrl c1358trrr (by decide +kernel) c1358trrl_closed c1358trrr_closed
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61390637270) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311226120901) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 10277912677
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1000f000fc033f0f3f0000c0f030033c0fff0
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c3f3e00f3c0f320c3f43ffd0c0c8303e
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 14117912677
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30fbcfd30cbc3e0304cfcf3f003c00c3c3003f0cfd
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 15397912677
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c3230f80fc00c3c3000f00c1
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 16677912677
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc0307c3c00c3c3000f00fc
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3fffc3e30cbc3230f8cfe
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 20517912677
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff3c3c03f03f000c3c3000f0cfc
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3ffbffe0fffc3e33fbc32f3f4c3230fbcfe
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 21797912677
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1c01d6ed000200075a475e2001d69237880075a400080001231d78800048c000000006008b980001808ae60000602378800048c
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1b8eadac500003ab5c4400036ad73903ae3ab6b16378d5b5bb48de201d6ed000755b5bb475e356d6ed00000003201
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2025211780020) c1364tll c1364tlr
noncomputable def c1364trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1b80038d60116000267af15800099e03ae000e3580448000382bc6edab6b140458003acdbc56000eb36f148000382
noncomputable def c1364trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2378d5b56df8de201d5abc00755b56df75e356d5b7c00200756afbc6e3ab63580ebb6ad8d6bc6edab6359d7880756af
noncomputable def c1364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63231940822) c1364trl c1364trr
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63273884357) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80756d5a3ab40018000), (unpackWindows 9 3 5 0x5e3703af1bc5d78800ebc56022c0020000), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2025211780020) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364trl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364trl.values = true := by
  decide +kernel
theorem c1364trr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364trr.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63231940822) c1364trl c1364trr (by decide +kernel) c1364trl_closed c1364trr_closed
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63273884357) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 23077912677
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff03fc3ff00c133f3c3c03f03f000c3c3000f3cfc
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffffe0ff8ffe0fffc3e33f83f230cbc3230fbcfe
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 239368677
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3230fbfcdcf34fcdc0cb0c1c3f00c100f003033c3cf003f03cd
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 239376677
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3400103070c100f00fc00c0cf0f3c30fc
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0c8c3230f8fcdc3343cdcf37fcd
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 239448677
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fb0323ff7ffd30c80c133f3cfc00f003033c3cf003f03fd
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 239456677
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c3f3c01030403cc0f0cf000c3030f3c00fc
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00fffdc0c8c320ff73fdf0f4cfdf3f4ffd
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 495408677
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80c100c003c03f0c0d
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 495424677
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc0300f803230c8c3e00340c10f0403c00c00f003f0c0d
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 495488677
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80c100c003c03f0c3d
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 495496677
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c3e03043c100c003c03f0c3d
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 8303360677
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c0c100c003c03f0c32
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 10863360677
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f300c03e30fbc0300c80c10f0403c00c00f003f0c32
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 21103360677
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0c100c003c03f0c32
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 23663360677
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef00c0c100c003c03f0c32
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 751416677
noncomputable def c1378tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x83b956ac6e6e001dab00080f956ac6e6e3e55ab1b9b800058c00000000601b9480001800008000163000200076ac
noncomputable def c1378tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80f9a5cc6e6eee6a6e00084f9a9b86e6f3e6a6e1b9b8f9a9b800213e55ab1b9bcf956ac00203e6a6e00083b9a9b8
noncomputable def c1378tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1897230063276) c1378tlll c1378tllr
noncomputable def c1378tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2edc8003e250001cd3a0448dc8003e258372000f895b9bcf9a5cc0020ee69731b9bbb9a5cc00213e697300000003201
noncomputable def c1378tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x734e84100093e69cd40084f9a7356e6f3e69cd40083b9a73500203e69cd5b9b8f9a7350008ee69cd5b9bbb9a735
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 553232181) c1378tlrl c1378tlrr
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1897183946188) c1378tll c1378tlr
noncomputable def c1378trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3376807cd65bb73cd4f974046807cd65041a01f35948dcf353e5d2373cd3b9760dcf34ee5dbb73cd3b9760dcf353e5d
noncomputable def c1378trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33768000c9e01160000e0b3758000382011a0003278106ea7cd65041ba773597376e9dcd65011ba9f3597376ea7cd65
noncomputable def c1378trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19035704677) c1378trll c1378trlr
noncomputable def c1378trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3375e9dcaea041601f2bab375807caea0417a772ba8106ea7ccd6cdda01f3358106e9dccd6cddba77335b376ea7ccd6
noncomputable def c1378trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2edcf353bf38373cd3afceedcf34ebf38373cd4efce0dc8003bf3cdd7a9f2ba88dc8000483bb72000120eedc8003bf3
noncomputable def c1378trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70307531498) c1378trrl c1378trrr
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70464818390) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120928321) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x353e69dc00f93e69dcd0f9ae6a7cd380018000), (unpackWindows 10 3 5 0x2edcc1b92372dcdc00866ed041a02340020000), c1378t⟩
theorem c1378tlll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlll.values = true := by
  decide +kernel
theorem c1378tllr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tllr.values = true := by
  decide +kernel
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1897230063276) c1378tlll c1378tllr (by decide +kernel) c1378tlll_closed c1378tllr_closed
theorem c1378tlrl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlrl.values = true := by
  decide +kernel
theorem c1378tlrr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlrr.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 553232181) c1378tlrl c1378tlrr (by decide +kernel) c1378tlrl_closed c1378tlrr_closed
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1897183946188) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trll_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trll.values = true := by
  decide +kernel
theorem c1378trlr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trlr.values = true := by
  decide +kernel
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19035704677) c1378trll c1378trlr (by decide +kernel) c1378trll_closed c1378trlr_closed
theorem c1378trrl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trrl.values = true := by
  decide +kernel
theorem c1378trrr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trrr.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70307531498) c1378trrl c1378trrr (by decide +kernel) c1378trrl_closed c1378trrr_closed
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70464818390) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120928321) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 751424677
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337cfc0304ccdf0f00fc00c3c3000f0cfc
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33ef0c8c3ef0f8f3e
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 1135424677
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3430320c33403cd03f340cfc00304003c000c00cf0003f003c1
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff33ffcc3cf30cfccf3f30fcf8f0330c0f8033e03cf830f3
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 6319360677
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033f0cccfef3c8c3ef3f8c32fff00c10ff003000f00fc3ff0cf2
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 12719360677
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc8c3e03c8c323cc8cf203040fc0ff003c00c03f00cf03c1
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcf3c3cc0ff03ff0fffcff33f3cc03333f8ffef0cc00f
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 25519360677
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83c130c83f203f03fc00c03f000f00c1
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ffbc330fcccff
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 8943360677
noncomputable def c1384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff3cfc03f0cfc0ff033c3cf0c3c00c003cf0f3f3c
noncomputable def c1384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3fbc33f03cc3ef0f8cf230cbc32f3c8cfe
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  decide +kernel
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 11503360677
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33e3fc8c3e3cc8c320cc8cf203040fc0ff003c00c00f00cf03c1
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fc0ffc3fccf3fcccf3f3cfc3333f8ffefccfff3
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 21743360677
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10ff0ffcfff0cfc00c003c03f3cfc
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30fbc3e33fbc33
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 24303360677
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f83fef0cc0c100c003c03f0c32
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 825032677
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3040fc00c003cc0f30fc
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333cccc3e03370cd30c8333
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 2623384677
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e033c00d00c8c3203f00c100c00f000f03c1
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 18495360677
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc0c100c003c03f0c32
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 19135360677
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f8c3e33f80c100c003c03f0c32
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 447544677
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cd0f3433c00c033000f00c1
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c33e33c8ff200f80fe
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 575544677
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83cd30c80c100c003c0cf00cd
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe030c33e33c8ff200f80fe
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 20489152677
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070fcc00403c00c00f0c3c00fc
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3230380cd0f073c13f070cd
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 20521152677
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040fcc3f3c01c3c003c00c303003c303c
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0cd30c8c3e3f07fc1f3043c1cf040cd
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 23049152677
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3070fc00c003c03f3001
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f23038c323f040cdc3340f2
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 23081152677
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c3c8c3e03370cdcf04fc1ff04c32
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 24706752677
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cd0f3433c00c033000f00c1
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c333c8ff2030c03f
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 24834752677
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83cd30c80c100c003c0cf00cd
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c333c8ff2030c03f
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 2768677
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc83cd30c8f320cf00c100c033000f00cd
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 79576677
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c3f0301cc0403c00c00f0c3c00fc
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c334c323038fc1c3043c1cf040cd
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 143576677
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c040010c0730100f00fc00c00f0c3c30fc
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c334c323038fc1c3043c1cf040cd
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 207576677
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300c8c3230380cd0f073c13f070cd
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 271576677
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c8c0e000c0cd0f073c13f070cd
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 399576677
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0030f040cd30c80fc0c040f000c0c3000f00c1
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 463576677
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c0cdc334c320f073c103070c13304fc1
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 527576677
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c3c10334c3203f030100c00f000f00c1
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 719576677
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c07301c3c003c00c0c3003c00fc
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c334c323038fc1c3043c1cf040cd
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 783576677
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc0cdc334c320f073c103070c13304fc1
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 847576677
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c3f0301cc0403c00c00f0c3c00fc
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c334c323038fc1c3043c1cf040cd
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 911576677
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0ccc32303b033ff040cd0f073c13f070cd
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 1103576677
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c0730100f303c00c00f0c3c00fc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf0cd30c8c0ecf04fc1c304cc10f040cd
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 111576677
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01c3f0301cc0403cc0f00f000c3030c3c00fc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc0303370cd30cb3c13f07cc1c304cc10f07fc1
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 175576677
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc070010c0730100f00fc00c00f0c3c30fc
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f0cd30c8c3e3f07fc1c3043c1cf040cd
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 239576677
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c10c073013c0703c03f30f000c00f000f30fc
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc03c33703230c8fc1ff043c13307cc1cf040cd
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 303576677
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00cc3230f8003ff040cd0f073c13f070cd
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 495576677
noncomputable def c1417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc03033400d3034c3203040010c0403c00c00f003f03c1
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  decide +kernel
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 559576677
noncomputable def c1418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef00c3c10334c3203f030100c00f000f00c1
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1418t⟩
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  decide +kernel
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1419M : Machine 4 := unpackMachine4 751576677
noncomputable def c1419tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5deacd622c177a8f588b0001ccd622c177ac7538b05deacd4e2c000747538b0001c3d622c177a8f538b05dea001e2c00070f538b05dea000163000000001805dd20000600002000058c001c001e2c000733538b0
noncomputable def c1419tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x177ac7585c45deacd6171000747585c45dea3d6171177ac7535c4001c3d6171000733585c45deacd4d71177a8f535c4001ccd4d71177a80075c45deb1d622c000700075c4001c3d4d71000747535c4
noncomputable def c1419tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953859760) c1419tlll c1419tllr
noncomputable def c1419tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x177ab35862d5dea3d618b4007335862d5deb1d4d8b577ab35362d001d1d4d8b40070f5862d5dea3d4d8b577a800762d001c3d4d8b6abb8003d25000003b1c45cbb8003d250008001d8b4007335362d
noncomputable def c1419tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cbbea71d5572ee03c7556abb80f1d5572efac33555cbbea6cd55aaefa9b3556abbeb0cd5572ee03b35540006a717390001ac45ce40006b0c7395deb1d618b40006a6c739000003c5ce6abb80ecd55
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1953859117) c1419tlrl c1419tlrr
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1419tll c1419tlr
noncomputable def c1419trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbd5788eb176f55ce3ac5d039788eb176f559e3ac5dbd57866b1740e59e3ac5d039738eb176f55cd9ac5dbd56766b1740e5cd9ac5dbd5601eb175cbbeb11d55aaefac475540e5807ac5d0396766b1740e5e19ac5d
noncomputable def c1419trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f55ce3abcebd5678eaf380e5ce3abcebd57866af3af55cd9abce0397866af380e59e3abcebd56766af3af55807abce0396766af3af558000b9ebd560000e080e58000b9e039601eaf380e5cd9abce
noncomputable def c1419trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1419trll c1419trlr
noncomputable def c1419trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f55e23a9e2bd5738ea7880e5e23a9e2bd5678ea78af55e19a9e2039678ea7880e5ce3a9e2bd57366a78af559d9a9e20397366a78af55807a9e2bd5788eaf380e5807a9e20396766a7880e5e19a9e2
noncomputable def c1419trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2abbeb11aebaaefa9c6badcbbeb11aebaaee03c6baeabbeb0caeb72ee03c6badcbbea71aebaaefa9b2baeabb80ecaeb72efa9b2baeabb8003aebaaee000120dcbb8003aeb72ee03b2badcbbeb0caeb
noncomputable def c1419trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974476997763) c1419trrl c1419trrr
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61708938190) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936661286229) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 3 5 0x311d4e3a3c75866a6cd1d9a00f51d619ac0f588ea6cd4c7a9eb11d4e203c75866a6c01d8001c0018000), (unpackWindows 8 3 5 0xaaeee5dd77a800ebd56072c0020000), c1419t⟩
theorem c1419tlll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlll.values = true := by
  decide +kernel
theorem c1419tllr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tllr.values = true := by
  decide +kernel
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953859760) c1419tlll c1419tllr (by decide +kernel) c1419tlll_closed c1419tllr_closed
theorem c1419tlrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrl.values = true := by
  decide +kernel
theorem c1419tlrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlrr.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1953859117) c1419tlrl c1419tlrr (by decide +kernel) c1419tlrl_closed c1419tlrr_closed
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trll_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trll.values = true := by
  decide +kernel
theorem c1419trlr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trlr.values = true := by
  decide +kernel
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1419trll c1419trlr (by decide +kernel) c1419trll_closed c1419trlr_closed
theorem c1419trrl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrl.values = true := by
  decide +kernel
theorem c1419trrr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trrr.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974476997763) c1419trrl c1419trrr (by decide +kernel) c1419trrl_closed c1419trrr_closed
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61708938190) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936661286229) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 815576677
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf01fc04301c3f3c01cc0403cc0f00f000c3030c3c00fc
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3303370cd30cb3c13f07cc1c304cc10f07fc1
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 879576677
noncomputable def c1421tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x700075c4001c7d4d7100071f588b0001d3d622c000763588b0001c7d4e2c00074f538b000000000600002000058c001c001e2c000763538b0
noncomputable def c1421tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x71f5362d001d3d4d8b5cbb8007d25bd6e001f494002000762d001d8d617100000003201001d8d4d7100071f585c4001d3d6171000000ec711
noncomputable def c1421tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1962227140) c1421tlll c1421tllr
noncomputable def c1421tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f5b9f53d5572ef3d4f5540006a717390001ac45ce5cbb9f53d550001a9b1ce40006b0c739001c7d618b40074f5862d001d8d618b400000f1739
noncomputable def c1421tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5dea03eb175cbbe358d55bd6f8d635540e580fac5dbd6e7d63555cbbcf58d5572ef8d4f556f5be353d5572ee7d63556f5bcf58d55
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254460431701) c1421tlrl c1421tlrr
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983198765) c1421tll c1421tlr
noncomputable def c1421trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe58000b9e5dea0002e797748000382add20000e0804580003820397ac6b17577aeb1ac5d0397a9eb17577aea7ac5dadeba9eb176b7aeb1ac5d
noncomputable def c1421trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe580fa9e25dea03ea7880e5eb1abce5debac6af3ab7aeb1abce0397a9eaf3977aea7abce039603eaf3977a80fabceadea03eaf3ab7aea7abce
noncomputable def c1421trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987820845982) c1421trll c1421trlr
noncomputable def c1421trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f5b8007aeb72ee7d4ebadcbb8000483bd6e000120dcbb8007aeb0397ac6a78977aeb1a9e20397a9ea78977aea7a9e2adeba9ea78ab7aeb1a9e2
noncomputable def c1421trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6f8d62badcbbcf58aebbd6f3d62badcbbe358aebbd6f8d4ebadcbb9f58aeb72ef3d4ebaef5bcf53aeb72ef8d4ebaef5b9f58aeb
noncomputable def c1421trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254410099435) c1421trrl c1421trrr
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987821869538) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987821870173) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ac6b53d00fac6b13d60fac63539ea67d4c0038000), (unpackWindows 8 3 5 0xbd6ee5deb7aaef5001c072c0020000), c1421t⟩
theorem c1421tlll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlll.values = true := by
  decide +kernel
theorem c1421tllr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tllr.values = true := by
  decide +kernel
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1962227140) c1421tlll c1421tllr (by decide +kernel) c1421tlll_closed c1421tllr_closed
theorem c1421tlrl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlrl.values = true := by
  decide +kernel
theorem c1421tlrr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlrr.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254460431701) c1421tlrl c1421tlrr (by decide +kernel) c1421tlrl_closed c1421tlrr_closed
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983198765) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trll.values = true := by
  decide +kernel
theorem c1421trlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trlr.values = true := by
  decide +kernel
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987820845982) c1421trll c1421trlr (by decide +kernel) c1421trll_closed c1421trlr_closed
theorem c1421trrl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trrl.values = true := by
  decide +kernel
theorem c1421trrr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trrr.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254410099435) c1421trrl c1421trrr (by decide +kernel) c1421trrl_closed c1421trrr_closed
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987821869538) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987821870173) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 943576677
noncomputable def c1422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0cc3c10334c3203f030100c00f000f00c1
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  decide +kernel
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 1071576677
noncomputable def c1423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3330c83c10334c3e0c04cfcf3f003c00c00f003f00c1
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  decide +kernel
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 2784677
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc8c320cc8f3203040cd00c003c0cf03cd
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 69992677
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3040fcc3f00c1c3c003c00c303003c303c
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc0e0c0f30303370cd0f073c13f04c32
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 73192677
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3001030403c00c00f0c3c00fc
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033038303cc0f0cdcf04fc10334c32
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 76392677
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33070fc03070c100f303c00c00f0c3c00fc
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc0e0c0f303c337032cf04fc10334c32
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 79592677
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3f00c1c30403c00c00f0c3c00fc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0cc323f040cdc334c0e
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 105192677
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c3f3c01030403cc0f00f000c3030c3c00fc
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff0330f8303cc0c0cdc334fc10f073c1ff04c32
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 111592677
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc1c3f00c1c30403cc0f00f000c3030c3c00fc
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0f0cd30cbfc1cf04fc10334c3e
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 130792677
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30c8303030403000f00cd
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 197992677
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc1c0f00fc00c303000f30fc
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc0e0c0f30330c80f23f040cdc3370f2
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 201192677
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070fc00c003c03f3001
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033038303cc0c0f203370cd30cb0f2
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 204392677
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c103f30fc00c003cc0f00c1
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc0e0c0f30330c80f203370cdc0cb0f2
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 207592677
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343c1cf04fc1c3f00c100c003c03f30c1
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0f0f200c8c3203c8c0e
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 233192677
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3043c103070c133040fcc3f003c00c3030c0f3c01
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff0330f8303cc0cc3203c80cd3f07fc1c3370f2
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 239592677
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc13307cc10f070fc030703c00c003c03f30c1
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff03f00c303cc0c0f2c3cb03203370cd30c8c3e
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 1538792677
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0cd00c003c0304c32
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 2818792677
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0c100c003c00040cd
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 4098792677
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0cd00c003c0304032
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 7938792677
noncomputable def c1441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c0cd00c003c0304c32
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1441t⟩
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  decide +kernel
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 9218792677
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0c100c003c00040cd
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 10498792677
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0cd00c003c0304032
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 14338792677
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c8303030c0c100c0c3000f00cd
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 15618792677
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c30703c00c303000f0c01
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303c334c320c0cf03
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 16898792677
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0cd00c003c0304c32
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 22018792677
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0cd00c003c0304c32
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 386792677
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20c0cc323cc8cf203040cd00c003c0cf03cd
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 450792677
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff20c0cf320f34c3233c8001030403c00c03300cf00cd
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 514792677
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc830330c8f3233c80cd0f3433c00c003c0304032
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 770792677
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccf0cd30cb333f3070c1330703c00c003c03040cd
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 2178792677
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc304cc1f30703c00c303000f00c1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf3330c8333cccff33
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 3458792677
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33c3370c1033700100c003c0304c32
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 4738792677
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3307cc103340c100c003cc0f30c1
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccf3f3ccf3330c8333cccff33
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 8578792677
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c323cc8fcd33343cd30c8f3c0304c3c00c003c0cf00cd
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3c33333ccff233cbcf2ffc8ff3
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 9858792677
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03cc320ccccf30304c0d00c003c00040cd
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 16258792677
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333c334c320cccf33
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 22658792677
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc83cd3f34c3203040cd00c003c0cf0ccd
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcff33fc833333cfc3f
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 1029992677
noncomputable def c1459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c33c33f000f00f000c3030ccc30f0
noncomputable def c1459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3043fcccf00fcc3f33fc
noncomputable def c1459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1459tll c1459tlr
noncomputable def c1459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccb3cd30cb0cdcf04fc103343cd
noncomputable def c1459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccccce3fc8c0e3c38fce
noncomputable def c1459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1459trl c1459trr
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1459t⟩
theorem c1459tll_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tll.values = true := by
  decide +kernel
theorem c1459tlr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tlr.values = true := by
  decide +kernel
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1459tll c1459tlr (by decide +kernel) c1459tll_closed c1459tlr_closed
theorem c1459trl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459trl.values = true := by
  decide +kernel
theorem c1459trr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459trr.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1459trl c1459trr (by decide +kernel) c1459trl_closed c1459trr_closed
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 1033192677
noncomputable def c1460tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc0fc003c0cf30f000c033003c0cf0
noncomputable def c1460tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f073010ff33fcc0040c1
noncomputable def c1460tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1460tll c1460tlr
noncomputable def c1460trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2cf34c323ccb0cdc03730d03343cd
noncomputable def c1460trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccccfce3038f0e3338c33
noncomputable def c1460tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1460trl c1460trr
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1460t⟩
theorem c1460tll_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tll.values = true := by
  decide +kernel
theorem c1460tlr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tlr.values = true := by
  decide +kernel
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1460tll c1460tlr (by decide +kernel) c1460tll_closed c1460tlr_closed
theorem c1460trl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460trl.values = true := by
  decide +kernel
theorem c1460trr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460trr.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1460trl c1460trr (by decide +kernel) c1460trl_closed c1460trr_closed
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 1036392677
noncomputable def c1461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcccf00fcc3f003cc0f30f000c00f033c033c
noncomputable def c1461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb0cd0f373cdcf04fc1c304cc10f040cd
noncomputable def c1461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1461tll c1461tlr
noncomputable def c1461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0ecfc8ff2003b0f233c8f320ccb33203c83f2
noncomputable def c1461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccf3ce3f38333c338ccecc38f0e03383ce
noncomputable def c1461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1461trl c1461trr
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1461t⟩
theorem c1461tll_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tll.values = true := by
  decide +kernel
theorem c1461tlr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tlr.values = true := by
  decide +kernel
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1461tll c1461tlr (by decide +kernel) c1461tll_closed c1461tlr_closed
theorem c1461trl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461trl.values = true := by
  decide +kernel
theorem c1461trr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461trr.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1461trl c1461trr (by decide +kernel) c1461trl_closed c1461trr_closed
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 1039592677
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33403cd033f000c100f043ff0000f00cf0000c030f00cfc000fc
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fcc0f33303ccccf30fc38c0330c0c8300e0cc380333
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 1065192677
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8001d49489a80077290000000c8053399d4d9d49ce6753675000029a320101127536751357000089c9d5c0002270002000048c000000006000001d4d180000875352308999d4d9d4
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x133a80ea6bb9cea03a9aec00000ea6934ce603aaada73980eaab6226a03a9aeeae88000382011203aaada75700075459cea001dca5357000754501120000e0889980eaab6
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321373562665) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a9a03a80038000), (unpackWindows 11 3 5 0x139d533a91359ce699cc899ceae4d5c02240020000), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321373562665) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 1090792677
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff20cccc323cc8cf203040cd00c003c0cf03cd
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 1157992677
noncomputable def c1465tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c1465tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc133043c1cf040c1c3f03fccff30c1
noncomputable def c1465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1465tll c1465tlr
noncomputable def c1465trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203cb0f233c8c32c3343cdcf34f32
noncomputable def c1465trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccccce3c380cec338fce
noncomputable def c1465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1465trl c1465trr
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1465t⟩
theorem c1465tll_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tll.values = true := by
  decide +kernel
theorem c1465tlr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tlr.values = true := by
  decide +kernel
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1465tll c1465tlr (by decide +kernel) c1465tll_closed c1465tlr_closed
theorem c1465trl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trl.values = true := by
  decide +kernel
theorem c1465trr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465trr.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1465trl c1465trr (by decide +kernel) c1465trl_closed c1465trr_closed
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 1161192677
noncomputable def c1466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc003c00c033003c033c
noncomputable def c1466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3400dc03430d0f073c1cc040c1c304fc1
noncomputable def c1466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1466tll c1466tlr
noncomputable def c1466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303b0f233c8ff230c8f32c3343cdcf340f2
noncomputable def c1466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf3333f38033033b0ce333b033
noncomputable def c1466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1466trl c1466trr
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1466t⟩
theorem c1466tll_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tll.values = true := by
  decide +kernel
theorem c1466tlr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tlr.values = true := by
  decide +kernel
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1466tll c1466tlr (by decide +kernel) c1466tll_closed c1466tlr_closed
theorem c1466trl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trl.values = true := by
  decide +kernel
theorem c1466trr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466trr.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1466trl c1466trr (by decide +kernel) c1466trl_closed c1466trr_closed
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 1164392677
noncomputable def c1467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3070fc0ff33fc0cf333c00c003cc0f00fc
noncomputable def c1467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320ccb3cd00cb03203370cd0f073c13f043cd
noncomputable def c1467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1467tll c1467tlr
noncomputable def c1467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0c38ff2003b00e33c83f23cc80f2c3cb3f2
noncomputable def c1467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfce0ccf33333383ce3c380cec33b3ce
noncomputable def c1467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1467trl c1467trr
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1467t⟩
theorem c1467tll_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tll.values = true := by
  decide +kernel
theorem c1467tlr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tlr.values = true := by
  decide +kernel
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1467tll c1467tlr (by decide +kernel) c1467tll_closed c1467tlr_closed
theorem c1467trl_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467trl.values = true := by
  decide +kernel
theorem c1467trr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467trr.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1467trl c1467trr (by decide +kernel) c1467trl_closed c1467trr_closed
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 1167592677
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c80cf200f340fcd0c0c800c100f0400fc000c0003c033f000cd
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f333fcc0f33303ccccf30fc38c0330ffc8300e0cc380333
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 24450832677
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c003c0304c32
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 24706832677
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3203f43fd30c833c00c033000f00c1
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f3fc83c330fc0ff
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 24834832677
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf320ff4c320cc80c100c003c0cf00fd
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f3fc83c330fc0ff
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 25090832677
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f33ff4c3203f403000f00c133f4c3f
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 1295648677
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30700c100ff303fc30ff0c3f0000f003f0000c30030c0fc3003c
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3003f00fd0c0c830ce0ff073fc103f070fc133f0400fd
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 2575648677
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1c030703fc30ff3000130fc0003c000c003f0c0fc003fc
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c30320c33b30cecff0400fdc3f04cfc10ff0700fd
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 3855648677
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0304c0c1c0ff0c3fc00304003cc00f303f0000c003f030fc003fc
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3003f00320c0c830cecff0400fdc3f04cfc10ff0700fd
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 7695648677
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce3003c0fc1003f43032000f003fc000c0303000fc000c1
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 8975648677
noncomputable def c1477tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89b0000cd00112d7b5f01304b5ed7c0011203b5f0000200ed4bc0008d7b52f130480ed7c0226cd7b72a089b00edca8826c03b72a000000ed79000000000600002000048c0000d7b5e4209b35edca8
noncomputable def c1477tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x876bda948981daf6a52260001da940003daf2010008001da9609800076a50000000c80489835ed4e48260d7b539089800ed4e42260000139209800004e4826003b53900001daf201
noncomputable def c1477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2240630754512) c1477tll c1477tlr
noncomputable def c1477trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c1276e6164044bdb98594c1200661653048014b49011200661640449db98594c12f6aad253049daab490112f6aad260983daf6a50008f6bda948983daf6a5011276aad240448014b49
noncomputable def c1477trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2264d7b54fe09935ed53f226403b54fc8990000a1f8264000287e09900ed53f0112f6be4d80449daf9364c1276be4d8044800793601120000e0930480003824c12001e4d9304bdaf936
noncomputable def c1477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1306942740569) c1477trl c1477trr
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2239856572069) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ed79daf6bda03b40038000), (unpackWindows 6 3 5 0x209811304c1202240020000), c1477t⟩
theorem c1477tll_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tll.values = true := by
  decide +kernel
theorem c1477tlr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tlr.values = true := by
  decide +kernel
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2240630754512) c1477tll c1477tlr (by decide +kernel) c1477tll_closed c1477tlr_closed
theorem c1477trl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trl.values = true := by
  decide +kernel
theorem c1477trr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477trr.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1306942740569) c1477trl c1477trr (by decide +kernel) c1477trl_closed c1477trr_closed
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2239856572069) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 10255648677
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c00fd0c0c830ce00ff000c1000c003f0000f00fc1
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 15375648677
noncomputable def c1479tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x89a35f3dac0000dcb5e40000772d790a6e803cf6b2978000048c0000000060297200001800008000123000000ed790
noncomputable def c1479tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d2e03b5f00002372d4bc0009dcb52f29ba7733dac2268dccf6b29ba3733dac2269dccf6b000200ed4bc
noncomputable def c1479tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2867484114348) c1479tlll c1479tllr
noncomputable def c1479tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d36d7f734374df72dcd00112d7f7340044f72dcd00112dcb734134db72dcd0dd36dcb734134df72dcd0
noncomputable def c1479tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8001da9534b8003811dd2e000e0440001daf2014d2e000080774b80002010000000c80400065af201
noncomputable def c1479tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3800431582416) c1479tlrl c1479tlrr
noncomputable def c1479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3799839070144) c1479tll c1479tlr
noncomputable def c1479trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29ba1dafedd4d16fee66d7745bfb99b5226876bfb75345e5b99b5000996e5a940023fb96a5dd16001e6d7745e5b99b5
noncomputable def c1479trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x112001e8d80448000382bc120000e093459daf9f5a6e996e5bb489a3fb96eda6e8fee5bb77459daf9f5
noncomputable def c1479trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591201539821) c1479trll c1479trlr
noncomputable def c1479trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdd36fee693b74de5b9a4e4d36fee693b74d9dafa4e0112fee68db74d8007a4e4d3676be93934de5b9a4e
noncomputable def c1479trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa6e8d7f579e9ba772d5e72268d7f579e9ba372d5e7a6e80002e7e9ba00ed5bf2268dcb579c89a772d5e7
noncomputable def c1479trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591094877087) c1479trrl c1479trrr
noncomputable def c1479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18494495286) c1479trl c1479trr
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2849710831269) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x35fd7f7396e4ed7f72d6e5a03b40038000), (unpackWindows 10 3 5 0x374da69bdd2e9a5e9ba1134a5e002240020000), c1479t⟩
theorem c1479tlll_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlll.values = true := by
  decide +kernel
theorem c1479tllr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tllr.values = true := by
  decide +kernel
theorem c1479tll_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2867484114348) c1479tlll c1479tllr (by decide +kernel) c1479tlll_closed c1479tllr_closed
theorem c1479tlrl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlrl.values = true := by
  decide +kernel
theorem c1479tlrr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlrr.values = true := by
  decide +kernel
theorem c1479tlr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3800431582416) c1479tlrl c1479tlrr (by decide +kernel) c1479tlrl_closed c1479tlrr_closed
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3799839070144) c1479tll c1479tlr (by decide +kernel) c1479tll_closed c1479tlr_closed
theorem c1479trll_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trll.values = true := by
  decide +kernel
theorem c1479trlr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trlr.values = true := by
  decide +kernel
theorem c1479trl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591201539821) c1479trll c1479trlr (by decide +kernel) c1479trll_closed c1479trlr_closed
theorem c1479trrl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trrl.values = true := by
  decide +kernel
theorem c1479trrr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trrr.values = true := by
  decide +kernel
theorem c1479trr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591094877087) c1479trrl c1479trrr (by decide +kernel) c1479trrl_closed c1479trrr_closed
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18494495286) c1479trl c1479trr (by decide +kernel) c1479trl_closed c1479trr_closed
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2849710831269) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 16655648677
noncomputable def c1480tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1137adeb0004480f7ac04c1603deb0170580f7ac000017ab5e4000200ed4bc00000000600002000048c000003b5e400025ead4bc
noncomputable def c1480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22615bd6eb400256f56a522607bd6eb60b81ef5bad000156bc80400200076a55c177adeb000000003201000076bc8040021ef56a5
noncomputable def c1480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307245771456) c1480tll c1480tlr
noncomputable def c1480trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c16001e1780449ef583601135bd60d9305800785e4c260000e0970980003822260001ef360b80007bcd01120000e080448007836
noncomputable def c1480trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20b85eb75d7226003dd75e0b800f75d722617add75c898000099f5c167bd6179305d6f585e5c175bd617a0b8000099f
noncomputable def c1480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307178915934) c1480trl c1480trr
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248506563501) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6e03deb7a9ef5bd5a03b40038000), (unpackWindows 7 3 5 0x105c08982e0b4c1602240020000), c1480t⟩
theorem c1480tll_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tll.values = true := by
  decide +kernel
theorem c1480tlr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tlr.values = true := by
  decide +kernel
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307245771456) c1480tll c1480tlr (by decide +kernel) c1480tll_closed c1480tlr_closed
theorem c1480trl_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480trl.values = true := by
  decide +kernel
theorem c1480trr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480trr.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307178915934) c1480trl c1480trr (by decide +kernel) c1480trl_closed c1480trr_closed
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248506563501) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 20495648677
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04003c00ff00ffc0cfc00ff0000c030f000fc03ff0
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce00ff40ffd0c0c83fce
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 21775648677
noncomputable def c1482tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11203b5f4134b80ed7d022680002f3000200ed4bc0008d7b52f297a0000bcc2268d7b6eb089a00edbaca5e803b6eb000000ed79000000000600002000048c0000d7b5e4297a35edbac
noncomputable def c1482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f4b9daba410112f6ae9040449daba41000876bda940023daf6a54d2e76ae9040001daf2010000f6bc806f4bb5ed7d00112d7b5f4134bb5ed7d00000000c80400200076a5
noncomputable def c1482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3250083256272) c1482tll c1482tlr
noncomputable def c1482trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbd2e0000e08044800783601120000e0889a3daf6dda5e8f6bdb7534b8000382226876bdb7489a00076dda5e8001db7534b8013a41bd2ef6ae9040448013a41bd2e004e90697a1daf6dd
noncomputable def c1482trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89835ed5bfa5e0d7b56fc89800ed5bf2260000267e978000099fa5e003b56fc044bdaf8364d2ef6be0d934b9daf836bd2e001e0d80449daf836bd2e76be0daf4bbdaf836
noncomputable def c1482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325936965686) c1482trl c1482trr
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326001601089) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ed79daf6bda03b40038000), (unpackWindows 7 3 5 0x17a5d34bd2f4226802240020000), c1482t⟩
theorem c1482tll_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tll.values = true := by
  decide +kernel
theorem c1482tlr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tlr.values = true := by
  decide +kernel
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3250083256272) c1482tll c1482tlr (by decide +kernel) c1482tll_closed c1482tlr_closed
theorem c1482trl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trl.values = true := by
  decide +kernel
theorem c1482trr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trr.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325936965686) c1482trl c1482trr (by decide +kernel) c1482trl_closed c1482trr_closed
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326001601089) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 23055648677
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd03ff400c103f0400fd000f003fc000c003f003fc00ffc
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce0c3c833f20ffc83fce
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 2607648677
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf000400c100ff303fcf0ff3c3f0000f003f0000c30030c0fc3003c
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fe3c03f00fd0c0c830fef3f04ffc1f03040fc1c3f0400fd
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 3887648677
noncomputable def c1485tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x200ef4c4226603be3c08d9e779da82366f8e76a26a9e779da800099de5ad153e0000a9c0008f8e5a9000000ef89000000000600002000048c4cf80002a726a9be39da8
noncomputable def c1485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x46ef3bccd4cf8001df555356f3bccd6cd51cef334046c73bccd6cd5bcef3355351df1ccd6cd477c733400200077a50000000c8040001df1201011277c7335535473bccd
noncomputable def c1485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840906992) c1485tll c1485tlr
noncomputable def c1485trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x469df19e654d51cee7995351df19e654d4001e6f9b3500079be6cd477c679933b000038254ec0000e0804480003822266001f9666a98007e599f2a0000e0804480079be
noncomputable def c1485trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aa79de55bc8d9e77956f236603bd51e6a9be3956f2366f8e55bc8998000b1f9aa60002c7db356f3b9e6011b1cee7995356f3b9e6011bbcee79a6a980ef547
noncomputable def c1485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1869727644134) c1485trl c1485trr
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1459752040405) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xde771cef3bcbe393be203bc0038000), (unpackWindows 11 3 5 0xa9f133e11b39aa644cc046b66a54d402240020000), c1485t⟩
theorem c1485tll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tll.values = true := by
  decide +kernel
theorem c1485tlr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlr.values = true := by
  decide +kernel
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840906992) c1485tll c1485tlr (by decide +kernel) c1485tll_closed c1485tlr_closed
theorem c1485trl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trl.values = true := by
  decide +kernel
theorem c1485trr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trr.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1869727644134) c1485trl c1485trr (by decide +kernel) c1485trl_closed c1485trr_closed
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1459752040405) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 7727648677
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe3c03c3032003f430fd3c0c803fc00304003c000c003f00c0f00fc1
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 14127648677
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10cff0f3fcfcff0003c000c3f03000fc003fc
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3c3fbf0fe3c0fc3032003f4f0fdfc3f430fe
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 15407648677
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x76bc80775b80002010000000c80735db5fdcd4dd6e03b5f00044b5fdcd44d6e000080400200ed4bc4e6a03cf6b379a80f3dacade000012300000000180adc80000600002000048c000003b5e4135b80ed7c0
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xde6a03b56febba8000b9f4e6a03b56febbc9dafaf6cd76001eb3889c9dafaf6226a0002e7ef048000382aeea76bfb740448000382cd56001e6d775b80038110008001da96b7800076a5226a76bfb740448007ab6
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330231916561) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b5e03b40038000), (unpackWindows 13 3 5 0x66bbaef244e775ba6b7aeebbcd539a9135ade002240020000), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330231916561) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 16687648677
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc13cff3f3fc0030403fc000c003f0000f033fc
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3c3fbf0fe3c0fff0323c3f7f0fd0c0c830fe
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 21807648677
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fe3c0fc00fd0c3f4303200ff000c1000c003f0000f00fc1
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 23087648677
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fc00fd0c0c830fe00ff000c1000c003f0000f00fc1
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 79656677
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b003c3f4fc103f4c320f040c1c3040fc00c003cc3f33c1
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 143656677
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300330c8c0e03f73c13f070fdc30400103040fc00c003cc3f03c1
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 207656677
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300330c8c0ec3f4fc103f40320f040c1c3040fc00c003cc3f33c1
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 271656677
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033038003c3f4fc103f4c320f040c1c3040fc00c003cc3f33c1
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 399656677
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0fd30c8c0e03f00c100c0c3000f03c1
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 463656677
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0c01030703c00c303000f00fc
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380fd0f073c13f070fd
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 527656677
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303f4c3230380c100c003c03f03c1
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1499M : Machine 4 := unpackMachine4 719656677
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303330c8c0e03f73c13f070fdc3070fc030403c00c0c3003f03c1
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 783656677
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0c01030703c00c303000f00fc
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3230380fd0f073c13f070fd
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 847656677
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033c3f4fc103f4c320f040c1c3040fc00c003cc3f33c1
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 911656677
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070fc00c003c03f00c1
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330ccc32ff040fdc3f4c0e
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 1103656677
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc3230380fdcf04fc1c3f4cc103070c103f003000f303cc3f03c1
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 111656677
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3f00c1c30703c00c303000f00fc
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c3f4c3230fbfc10f073c13f040fd
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 175656677
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3230f80fd3f07fc1c3f43c103070c1c3f003000f00fcc0073c1
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 239656677
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c133040fc00c003cc0f30fc
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03c0c8c3230f80fdcf04fc1ff070fd
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 303656677
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070fc00c003c03f00c1
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00cc32ff040fdc3f4c3e
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 495656677
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fd30c8c3e03043c100c003c03f0c3d
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 559656677
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303f4c3230f80c100c003c03f03c1
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 815656677
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c3f4c3230fbfc10f073c13f040fd
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 943656677
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3303f4c3230f80c100c003c03f03c1
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 1071656677
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc3303f4c3230fbcfc03040fc00c003c33f03c1
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 1295664677
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f070fc10030700c13030403fcc0ff0003c000c30030c00f0c3fc
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3003f03f230fc830cec03f430320ff073fc1003f403f2
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 2575664677
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc133f0400c1c03040fc1c0ff0c3fc000c0003c00ff30001
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003cc3f20c33b30ce0c0c803f2cff0400fdc03f703f2
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 3855664677
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f04cfc1c0304c0c103f0703fc30ff3003c000c0003c00ff000c1
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3003f03f230fc830cec00c83032cff0400fdc03f403f2
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 7695664677
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce3003c00fd0c0c803f200ff000c1000c03030000f00fc1
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 8975664677
noncomputable def c1517tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x189b2debcd024ec000334189b00ebcd024ec03af3400022deb9bc00000000600002000048c000803ae6f189b0000cd0
noncomputable def c1517tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x75bc8049362deb4e40000000c80493600eb4e46258000139093600004e4625803ad3918962deb4e4
noncomputable def c1517tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634361134288) c1517tlll c1517tllr
noncomputable def c1517tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b120052d058963d6f5a524d8f5bd6958961d6f5a50008001d69589600075a524d8001d6949361d6f5a5
noncomputable def c1517tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x875bd7366c4bd74b410126f5d2d040499d74b4101260052d052c49d74b419b1275d2d052c4bd74b41
noncomputable def c1517tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2664087767873) c1517tlrl c1517tlrr
noncomputable def c1517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64418305) c1517tll c1517tlr
noncomputable def c1517trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b12f5e59640499d796594b12f5e59652c49d796594b1200659666c48019659012600659666c49d79659
noncomputable def c1517trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x126001e0b92c4800782e9b12001e0b800000eb79201120000e092c480003829b120000e080002deb792
noncomputable def c1517trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19794466393) c1517trll c1517trlr
noncomputable def c1517trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12603adec92c480eb7b29b1203adeca6c4bd6f82e9b1275be0b80499d6f82e4b12f5be0b8049bd6f82e
noncomputable def c1517trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x24e0b7ae8fc93800eba3f6260b7ae8fc9380000a1f9b12b7adec8049adeb7b26260000287d89800eba3f
noncomputable def c1517trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289746298802) c1517trrl c1517trrr
noncomputable def c1517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289729013806) c1517trl c1517trr
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 601290189) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1eb79d6f5bd603ac0038000), (unpackWindows 7 3 5 0x24c936312c9b1296240020000), c1517t⟩
theorem c1517tlll_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlll.values = true := by
  decide +kernel
theorem c1517tllr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tllr.values = true := by
  decide +kernel
theorem c1517tll_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634361134288) c1517tlll c1517tllr (by decide +kernel) c1517tlll_closed c1517tllr_closed
theorem c1517tlrl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlrl.values = true := by
  decide +kernel
theorem c1517tlrr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlrr.values = true := by
  decide +kernel
theorem c1517tlr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2664087767873) c1517tlrl c1517tlrr (by decide +kernel) c1517tlrl_closed c1517tlrr_closed
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64418305) c1517tll c1517tlr (by decide +kernel) c1517tll_closed c1517tlr_closed
theorem c1517trll_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trll.values = true := by
  decide +kernel
theorem c1517trlr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trlr.values = true := by
  decide +kernel
theorem c1517trl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19794466393) c1517trll c1517trlr (by decide +kernel) c1517trll_closed c1517trlr_closed
theorem c1517trrl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trrl.values = true := by
  decide +kernel
theorem c1517trrr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trrr.values = true := by
  decide +kernel
theorem c1517trr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289746298802) c1517trrl c1517trrr (by decide +kernel) c1517trrl_closed c1517trrr_closed
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289729013806) c1517trl c1517trr (by decide +kernel) c1517trl_closed c1517trr_closed
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 601290189) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 10255664677
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003c303200fc830ce003040fc1000c0003c00ff000fd
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 15375664677
noncomputable def c1519tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffcc0ff0c3fc03ff0c03c000c0c030000f003fc
noncomputable def c1519tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0730c103f0700c10c00730010030430c1
noncomputable def c1519tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1519tlll c1519tllr
noncomputable def c1519tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fdc03f4c0fd0c3f7303d0ff073fc10c0f400fd
noncomputable def c1519tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cb3ffd0c0c8cffdccff40ffdc3ff43ffd
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1519tlrl c1519tlrr
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1519tll c1519tlr
noncomputable def c1519trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2c3fc8cff20ffcb33f2c0fc8c3f20cfc80ff2
noncomputable def c1519trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3b03ce30f3b30cec0338c0ce0c33803ce
noncomputable def c1519trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1519trll c1519trlr
noncomputable def c1519trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00fc3fce03f3b0fce33f3b3fce
noncomputable def c1519trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffc0fffc3fff03ffc03fcc0ff00ffcc3ff
noncomputable def c1519trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1519trrl c1519trrr
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1519t⟩
theorem c1519tlll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlll.values = true := by
  decide +kernel
theorem c1519tllr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tllr.values = true := by
  decide +kernel
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1519tlll c1519tllr (by decide +kernel) c1519tlll_closed c1519tllr_closed
theorem c1519tlrl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlrl.values = true := by
  decide +kernel
theorem c1519tlrr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlrr.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1519tlrl c1519tlrr (by decide +kernel) c1519tlrl_closed c1519tlrr_closed
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trll.values = true := by
  decide +kernel
theorem c1519trlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trlr.values = true := by
  decide +kernel
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1519trll c1519trlr (by decide +kernel) c1519trll_closed c1519trlr_closed
theorem c1519trrl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trrl.values = true := by
  decide +kernel
theorem c1519trrr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trrr.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1519trrl c1519trrr (by decide +kernel) c1519trrl_closed c1519trrr_closed
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 16655664677
noncomputable def c1520tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x95bd5714000556d2010008001d6940021ef55c500097aae2d0000000320100000000600002000048c000803ae2d00001d6d201
noncomputable def c1520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17aada4a2e980003829ba60000e0800000eb692245d5bd6f35d3756f5bcd74dc001ef349171ef5bcd74dc7bd6f340448000382
noncomputable def c1520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624649337805) c1520tll c1520tlr
noncomputable def c1520trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ba6001dd7a2e9deb7aba9ba77adeaea2e9800775e8ba603deaea6e980f7aba01227bd5cb8048d6f572e012203deae8048deb7aba
noncomputable def c1520trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d375eb79d7245c03de75dd3700f79d7245d7ade75c917000099f9ba67bd5d7a2e9d6f575e9ba75bd5d79d37000099f
noncomputable def c1520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2399174350686) c1520trl c1520trr
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19461601070) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6e03deb7a9ef5bd5603ac0038000), (unpackWindows 7 3 5 0x1374e2e9809174dc48b80020000), c1520t⟩
theorem c1520tll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tll.values = true := by
  decide +kernel
theorem c1520tlr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlr.values = true := by
  decide +kernel
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624649337805) c1520tll c1520tlr (by decide +kernel) c1520tll_closed c1520tlr_closed
theorem c1520trl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trl.values = true := by
  decide +kernel
theorem c1520trr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trr.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2399174350686) c1520trl c1520trr (by decide +kernel) c1520trl_closed c1520trr_closed
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19461601070) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 20495664677
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd00ff40ffc003040fc10ffc0003c000c030f00cfc003fc
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce0c0c803f203fc83fce
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 21775664677
noncomputable def c1522tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd5b480400200075a50000000c80491a2dabbcca5e8b6aef300001d6d201246803aef3091a0000bcca5e80002f3000200eb8b400000000600002000048c0008b6ae2d297a00ebbcc
noncomputable def c1522tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x297a00075dd246875b5774002356d5c5bd2ed5ce8e40021d6d5c52468001d776f4b9d73a390122d5ce8e40489d73a398d2e004e8e6f4b8013a398d2e75ce8e634bb573a39
noncomputable def c1522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19461651001) c1522tll c1522tlr
noncomputable def c1522trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbd2e75b5cb8048b56d72e012275b5cba34b800772ebd2e001dcba34b9d6d72e0000b6ada4af4b8000382000003ada4804480003822468d5b577697a356d5dd8d2e0000e08048800772e
noncomputable def c1522trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9172dab9b7a5dcb6ae6dc91700eb9b7245c000267e977000099fa5dc03ae6dc048adab6d28d2eb6adb4a34b80eb6d2bd2ed5b5cb804880eb6d2bd2e03adb4af4badab6d2
noncomputable def c1522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2425504585518) c1522trl c1522trr
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2850278528477) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab69d6d5b5603ac0038000), (unpackWindows 7 3 5 0x17a5e34bd2f4246802440020000), c1522t⟩
theorem c1522tll_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tll.values = true := by
  decide +kernel
theorem c1522tlr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tlr.values = true := by
  decide +kernel
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19461651001) c1522tll c1522tlr (by decide +kernel) c1522tll_closed c1522tlr_closed
theorem c1522trl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522trl.values = true := by
  decide +kernel
theorem c1522trr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522trr.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2425504585518) c1522trl c1522trr (by decide +kernel) c1522trl_closed c1522trr_closed
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2850278528477) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 23055664677
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30320c3c800fd00ff40ffd03ff000c1000c0003c00ff00fc1
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc03f303fcc3ff0c33833ce0cfc80ff20ffc83fce
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 15391664677
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c1c304c010304cc10ff00fcc3f003c00c3030c0f33fc
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00fccce3f3b03f3fc83f2cfcb3fdc3f43fd30c8c0e
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 1327664677
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6caa75bf3149588003d59ac74001d6940001d6f2010008001d69404a9d6fcc5936403aeaf000200ebabc236403aeaf0002000048c00000000602b1b0000180ac7400012300000003201
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11a75be59db269d6f96725620002c7c95880eb7ea956203adfaa5588000b1f2364b7e5b59b2a80078ae0008b7e5b5800000eb79201120000e0a3a48000382012a001e2ba4d92df96d6
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2566377192793) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ade03ac0038000), (unpackWindows 11 3 5 0x158e9b2a8095936446ca55892b16c9a02340020000), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2566377192793) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 2607664677
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03040fc1f000400c1c030403fcc0ff0003c000c30030c00f3c3fc
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fe3c03f03f2f0fc830fec03f43032f3f04ffc1003f403f2
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 7727664677
noncomputable def c1527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc03cf03f3c00ff0033c000c0003c0c0f0333c
noncomputable def c1527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03203ff43ffd0c0c803fd03f0400fd0c3f433fd
noncomputable def c1527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1527tll c1527tlr
noncomputable def c1527trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fe0ffc8fff20c3f8f3f23c3c803f20cfc80ff2
noncomputable def c1527trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf0cf3cf3cf0ff3c30cf03ff83ffe3c03cf0cf
noncomputable def c1527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1527trl c1527trr
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1527t⟩
theorem c1527tll_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tll.values = true := by
  decide +kernel
theorem c1527tlr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tlr.values = true := by
  decide +kernel
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1527tll c1527tlr (by decide +kernel) c1527tll_closed c1527tlr_closed
theorem c1527trl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527trl.values = true := by
  decide +kernel
theorem c1527trr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527trr.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1527trl c1527trr (by decide +kernel) c1527trl_closed c1527trr_closed
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 14127664677
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f40fc1003f4f0fdfc0f003fc000c3f030000f000c1
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffcff8f03f3c3fc33fefc0c803f20c3f8f3fe
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 15407664677
noncomputable def c1529tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0c103f07f00100304f0c1f00f003fc000c3c030000f00ffc
noncomputable def c1529tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c83ffd3fff7fffdfc3f4f3fd003f7c0fd3c3f7f3fd
noncomputable def c1529tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1529tll c1529tlr
noncomputable def c1529trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe3fff8f3fefcff80ffe3c3fbf0fe3cfcbf3f20c3f833fe
noncomputable def c1529trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffff3ff0fffcfffffc3fc33ff3c0fff03f3c3fcf3ff
noncomputable def c1529tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c1529trl c1529trr
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1529t⟩
theorem c1529tll_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tll.values = true := by
  decide +kernel
theorem c1529tlr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tlr.values = true := by
  decide +kernel
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1529tll c1529tlr (by decide +kernel) c1529tll_closed c1529tlr_closed
theorem c1529trl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trl.values = true := by
  decide +kernel
theorem c1529trr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529trr.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c1529trl c1529trr (by decide +kernel) c1529trl_closed c1529trr_closed
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 21807664677
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd0c0c833fd0c3f403fd03ff400c103f0403fc000c0003c03ff000fd
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffc33ff0c3fcf0ff3cffc0ffe0fff803fe03fc830fe0cff8f03f
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 23087664677
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fc303200fc830fe003040fc1000c0003c00ff000fd
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 14143664677
noncomputable def c1532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f3f0fc00ff3f03c000c0003c3c0f030fc
noncomputable def c1532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2fc3f43032fc0c800fdfcff000c103f04f0fd
noncomputable def c1532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1532tll c1532tlr
noncomputable def c1532trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3cffbf3fe0c3fff0fefc0f830fe3c3f833fe
noncomputable def c1532trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c1532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c1532trl c1532trr
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1532t⟩
theorem c1532tll_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tll.values = true := by
  decide +kernel
theorem c1532tlr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tlr.values = true := by
  decide +kernel
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1532tll c1532tlr (by decide +kernel) c1532tll_closed c1532tlr_closed
theorem c1532trl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trl.values = true := by
  decide +kernel
theorem c1532trr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trr.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c1532trl c1532trr (by decide +kernel) c1532trl_closed c1532trr_closed
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 70072677
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0cc3203f70fd303b0c1c3f00c1c0f0030c0c003c03f0cc1
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 73272677
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3303b0fd30c83c3c30700103040fc00c003cc3f00fd
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 76472677
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0cc32c3f70323038cc103070c103f003000f303cc3f00fd
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 79672677
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c00cc3230383c303f40c1c3040fc00c003cc3f30fd
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 105272677
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3c01030703c00c303000f00fc
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cc32f3040fdc3f4c3e
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 111672677
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3f00c1c30703c00c303000f00fc
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0cc3e03f70fd30cbc03
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 198072677
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80ce030403000f00fd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 201272677
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0cc3200380ce030403d00c003c00040fd
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 204472677
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330c800e03380fd00c003c0304032
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 1538872677
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30c83c3030403000f00fd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 2818872677
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033cc32030c3c3030403d00c003c00040fd
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 7938872677
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c83c30ff40c103f403c00c03300cf0c32
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 10498872677
noncomputable def c1545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c83c330c80fd0ff433c00c003c0304332
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1545t⟩
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  decide +kernel
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 15618872677
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc320f0cc3d00c003c03040fd
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 386872677
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc83c330c8f3233c80c103f403c00c03300cf03fd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 454072677
noncomputable def c1548tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf33f000f303c03c30f000c3030ccc03f0
noncomputable def c1548tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc10c07301c3f03fccff0f01
noncomputable def c1548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1548tll c1548tlr
noncomputable def c1548trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3fd30c8f3203f70fd3f0433dccf43fd
noncomputable def c1548trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c33f380c33038f0e333b0c3
noncomputable def c1548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1548trl c1548trr
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1548t⟩
theorem c1548tll_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tll.values = true := by
  decide +kernel
theorem c1548tlr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tlr.values = true := by
  decide +kernel
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1548tll c1548tlr (by decide +kernel) c1548tll_closed c1548tlr_closed
theorem c1548trl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548trl.values = true := by
  decide +kernel
theorem c1548trr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548trr.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1548trl c1548trr (by decide +kernel) c1548trl_closed c1548trr_closed
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 457272677
noncomputable def c1549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f003c0cf00fcc3c03f000c033003c33f0
noncomputable def c1549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1cc04f01cff30010c040c1
noncomputable def c1549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1549tll c1549tlr
noncomputable def c1549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c323cc8cf2c3f43fd0cf733d03f73fd
noncomputable def c1549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3330c3c3cf0c0c33c38cce3f3b0c3
noncomputable def c1549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1549trl c1549trr
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1549t⟩
theorem c1549tll_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tll.values = true := by
  decide +kernel
theorem c1549tlr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tlr.values = true := by
  decide +kernel
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1549tll c1549tlr (by decide +kernel) c1549tll_closed c1549tlr_closed
theorem c1549trl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549trl.values = true := by
  decide +kernel
theorem c1549trr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549trr.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1549trl c1549trr (by decide +kernel) c1549trl_closed c1549trr_closed
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 460472677
noncomputable def c1550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0301c3f333c03f03fcc0f33f000f30f000c00f00fc033c
noncomputable def c1550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4032c3f733d03f43fd3f043c1cf070c13c040c1330433d
noncomputable def c1550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1550tll c1550tlr
noncomputable def c1550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303830e003b3f23fcb00e33c80f2c3cb33230c83323cc83f2
noncomputable def c1550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0c3cecf3b0ce3c380ce3338fce
noncomputable def c1550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1550trl c1550trr
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1550t⟩
theorem c1550tll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tll.values = true := by
  decide +kernel
theorem c1550tlr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlr.values = true := by
  decide +kernel
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1550tll c1550tlr (by decide +kernel) c1550tll_closed c1550tlr_closed
theorem c1550trl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trl.values = true := by
  decide +kernel
theorem c1550trr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trr.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1550trl c1550trr (by decide +kernel) c1550trl_closed c1550trr_closed
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 514872677
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc83c30cc8f3233c80fd0ff433c00c003c0304c32
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 710072677
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f3f00c1c30703c00c303000f0cfc
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc0e03f70fd30c83f3
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 713272677
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f03b0fd30c83f3c3070010304cfc00c003cf3f00fd
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 716472677
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13304cfc00c003cc0f3cfc
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc0ec3f703230c83f3
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 719672677
noncomputable def c1555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03330cbc0e0fcc0fd03070c133f003030c003cf3f30fd
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1555t⟩
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  decide +kernel
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 732472677
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0fccc320038c0e03040fd00c003c33f0032
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 745272677
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1f3f3c01030703c00c303000f0cfc
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccc32f3040fdc3f7c3e
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 758072677
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc32f0f80c100c003c33f00fd
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 764472677
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80c10f040fd33f03fc00c003c03f0ffc
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 5890872677
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f70c133040fdc0f0c0100c303000f00c1
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff330c80330fcc00f
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 8450872677
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83f33cc8ffd30c8cf233f40c103f403c00c03300cf03fd
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 11010872677
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc83f33cc8c320cc8cf20ff40fd33f433c00c003c0304ffd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 18690872677
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fd3307cc1c3f7c01030403c00c3030c0f30c1
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 838072677
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccccef33b3f3c3f70c103f703c00c003c0304c32
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 841272677
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0f40fdc3f40c100c003cc0070c1
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf3333bcce33cc3f3
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 844472677
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3f33b00e33383f300c80fdc3f40c100c003cc304c32
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 2178872677
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3fcc3f3cfcfff3c3f70c103f703c00c003c0304c32
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 3458872677
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0f40fdc3f40c100c003cc0070c1
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333cff3f3cc3f3cfcfff3
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 16258872677
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc320fcfc3d00c003c03040fd
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 1030072677
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc1cff30fc0ff00c1c0f0ff000f03f000c3030cfc00fc
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fccfce3038cce0fcc3fdcff40fdcf04fc1c3f4c32
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 1033272677
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073fcc0070c1c3f003c03f33f000c03f03fc03fc
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf33338fce0fcf3fd30cb0fdc0f40fd0ff4c0e
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 1036472677
noncomputable def c1572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f303c03f0ff000c03f0cfc003c
noncomputable def c1572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f73c13f04cc1cff00c1c3043c1
noncomputable def c1572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1572tll c1572tlr
noncomputable def c1572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec03b0320ff73fd00c8c32
noncomputable def c1572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3cec338cce0f38fce
noncomputable def c1572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1572trl c1572trr
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1572t⟩
theorem c1572tll_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tll.values = true := by
  decide +kernel
theorem c1572tlr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tlr.values = true := by
  decide +kernel
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1572tll c1572tlr (by decide +kernel) c1572tll_closed c1572tlr_closed
theorem c1572trl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trl.values = true := by
  decide +kernel
theorem c1572trr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572trr.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1572trl c1572trr (by decide +kernel) c1572trl_closed c1572trr_closed
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 1094072677
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33043c1cff00c1c3040fcc3f003c00c3030c0f03fc
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff33338fce0fcf3fd30cb0fd3f040fd0ff4c0e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 1097272677
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf04fc103070c10f043fccff00fc00c003cc3f3001
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff33f38cf30fccc3230383fd03f70fdcff4cce
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 1100472677
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f73c133043c13f040c10ff33fc03f003000f303cc3f30c1
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cf38cce0f38fce033b00e3038c3200cb032003b0ce
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 1158072677
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdcf04fc133040c1c3043c10ff00fcc3f003c00c3030c0f33fc
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff33f383cecf383f3303b3f23fc8c320ff73fd0fc8cce
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 1161272677
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fdc0f40fdcf070c10f04fc1c0043fccff00fc00c003cc3f00c1
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cf3ce3f383f33338ff230383f2cff4c32cfc83ce
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 1164472677
noncomputable def c1578tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3043fccff00fc00c003cc0f30fc
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff4fc133043c1cf040fd
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1578tll c1578tlr
noncomputable def c1578trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec03b3f2c0c8c320fc8ff2
noncomputable def c1578trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3cec338cce0f38fce
noncomputable def c1578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1578trl c1578trr
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1578t⟩
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tll.values = true := by
  decide +kernel
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tlr.values = true := by
  decide +kernel
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578trl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578trl.values = true := by
  decide +kernel
theorem c1578trr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578trr.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1578trl c1578trr (by decide +kernel) c1578trl_closed c1578trr_closed
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 1033312677
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3001030403c00c00f0c3c00fc
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0cec338c32cf04fc10034c0e
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 1033352677
noncomputable def c1580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fc0ff003c0cf00fcc3c0cf000c033003c03f0
noncomputable def c1580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34fc1003700dc3043c1c00730103073c1
noncomputable def c1580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1580tll c1580tlr
noncomputable def c1580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0338cf23fc8c0ecf34c3203370cd0f34f32
noncomputable def c1580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf3333f3803333383cecf3b033
noncomputable def c1580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1580trl c1580trr
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1580t⟩
theorem c1580tll_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tll.values = true := by
  decide +kernel
theorem c1580tlr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tlr.values = true := by
  decide +kernel
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1580tll c1580tlr (by decide +kernel) c1580tll_closed c1580tlr_closed
theorem c1580trl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trl.values = true := by
  decide +kernel
theorem c1580trr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580trr.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1580trl c1580trr (by decide +kernel) c1580trl_closed c1580trr_closed
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 393432677
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403d0cf433c00c033000f00c1
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3ce030cff230c8f3233c80ce
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 457432677
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070010c0730100f00fc00c00f0c3c30fc
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec3380c300f4c320f073c13f04c0e
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 1033432677
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf73c13f070c1c0040c10f043fc03f30fc3fc00300fc33f000f33fc
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3c3ccfce03cccf3c338c0e033b3fdc3f43fd30c8cce
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 1097432677
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3070fc00c003c03f3001
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf0ce03ccc0e3f0403d30c80ce
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 14095728677
noncomputable def c1585tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303ccccc0003c0c0f00330000c03030cc0c03330
noncomputable def c1585tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd033340cc10ccf3333c0030400cd
noncomputable def c1585tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c1585tll c1585tlr
noncomputable def c1585trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33800ce0c3383cf23c0c830f23c3c8fcf2
noncomputable def c1585trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fcc0ff033fcc03f0cf3b33ce000fc00ff
noncomputable def c1585tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1585trl c1585trr
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1585t⟩
theorem c1585tll_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tll.values = true := by
  decide +kernel
theorem c1585tlr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tlr.values = true := by
  decide +kernel
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c1585tll c1585tlr (by decide +kernel) c1585tll_closed c1585tlr_closed
theorem c1585trl_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trl.values = true := by
  decide +kernel
theorem c1585trr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585trr.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1585trl c1585trr (by decide +kernel) c1585trl_closed c1585trr_closed
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 2) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 20559680677
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070fc030403c00c00f0c3c00fc
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cec00cc0ecf04fc130c80ce
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 20623680677
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0001030403c00c00f0c3c00fc
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cec00cc0ecf04fc130c80ce
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 20751680677
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c3f00c1c30403c00c00f0c3c00fc
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003c00c0ce3f04c32303b0ce
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 20943680677
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec33b0033f04c3233043c1cf04c0e
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 21007680677
noncomputable def c1590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300300fcc3230380ce03f00c100c00f000f03c1
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1590t⟩
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  decide +kernel
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 21071680677
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f30380cec00c0c10f0403c00c00f003f0c32
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 21263680677
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec33b0333f04c3233043c1cf04c0e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 21327680677
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3070fc030403c00c00f0c3c00fc
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cec0ccc0ecf04fc130c80ce
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 21391680677
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c100f00fc00c00f0c3c30fc
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0ccc33f0cc0ceff04c32303b0ce
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 21583680677
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c103f30fc030403c00c00f0c3c303c
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0cec0ccc320f073c13f04c0e
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 24719680677
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc833c00c033000f00c1
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3c303383ce030c03f
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 24783680677
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf010304301c3f0c01cc0403cc0f00f000c3030c3c00fc
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30c03fc33b003030cc32303b3c133043c13f040ce
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 25359680677
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300fc00f30033830ce0c3cc00c103f04003c000c003f000ff03032
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 2) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 25423680677
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133040fc00c003cc0f30fc
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc0cc0f3c3cc0ce3f04c32303b0ce
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 153312677
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce000cc320f0400d30380010c0403c00c00f003f00c1
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 281312677
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380030034c323038301030403c00c00f003f03c1
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 793312677
noncomputable def c1602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c3f0c010c0403cc0f00f000c3030c3c00fc
noncomputable def c1602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33803330c8c0e0338fc100343c1c304cc1cf0700d
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1602t⟩
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  decide +kernel
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 921312677
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc330338c3230380330f04301030403c00c00f003f000d
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 281352677
noncomputable def c1604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380030034c323038301030403c00c00f003f03c1
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1604t⟩
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  decide +kernel
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 793352677
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc307f010307301f0043013c070fcc0f00fcc3c0030c0c00f000f0c01
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33c338c0e0338033c037fc100373c1f3043c13f04c32
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 921352677
noncomputable def c1606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc330338c3230380330f04301030403c00c00f003f000d
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1606t⟩
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  decide +kernel
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 153392677
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0103070010c0730100f00fc00c00f0c3c30fc
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc0e033b0ce00f703d0f073c13f04c32
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 281392677
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300c0cec338003c0f4c32cf04fc100f4c0e
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 793392677
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1cc07c010c04f0103f003cc0f00f000c3030c3c30fc
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce30ccc0ec0f4c320338fc1ff043c13307cc1cf0403d
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 921392677
noncomputable def c1610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc0e00f4c320338301030403c00c00f003f03c1
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  decide +kernel
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 729432677
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf433d03043fc0c043c13cf0c3c0cf03f000c00f000f00fc
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380f33338f0e03383ceffcbcf23fcbf32f0c8f3233c8c0e
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 159680677
noncomputable def c1612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x338303030403000f0c32
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1612t⟩
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  decide +kernel
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 2847680677
noncomputable def c1613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030c0c100c003c0004c32
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1613t⟩
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  decide +kernel
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 15647680677
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c30703c00c303000f0c01
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f303033b0ce0c0cf03
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 415680677
noncomputable def c1615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0c0ccf23fc80ce0304c3200c003c0cf0f32
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1615t⟩
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  decide +kernel
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 479680677
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ce0c0cff23cc8cf20338001030403c00c03300cf0c32
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 735696677
noncomputable def c1617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0ccc0cd0f34c3200040c100c0cf000f000d
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1617t⟩
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  decide +kernel
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 735728677
noncomputable def c1618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33303383ce33c8c323cc8ff2030403c0cf0cf000c03303fc03cd
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1618t⟩
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  decide +kernel
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 735776677
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf307c3d03070c1330403cc0f0cf000c3030f3c3c01
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33c338333cccfffd30cb3fdf3f43fd3ff40ce
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 799680677
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccc0cec33b333f3070c1330703c00c003c0304c32
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 3487680677
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33033b0c130cb00100c003c03070ce
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 8607680677
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf23fcbf32f0c8f3233c8f3c0304c3c00c003c0cf0c32
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03c30ffc3c33333cc3ce0338cce3f38ff3
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 16287680677
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333033b0ce0cccf33
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 21407680677
noncomputable def c1624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc333f0380ce33ccc3203043c103f003003c003c33f0c0e
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1624t⟩
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  decide +kernel
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 16415680677
noncomputable def c1625tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fc000f0c03c003f00cf0000c0c030303c0ccf0
noncomputable def c1625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30400c10c3043301333f03001cc0073301
noncomputable def c1625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1625tll c1625tlr
noncomputable def c1625trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3b300e0cc3b30320cf0733c10c0c8300e
noncomputable def c1625trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fcc03f030ff33333033803330cccc003f
noncomputable def c1625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c1625trl c1625trr
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1625t⟩
theorem c1625tll_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tll.values = true := by
  decide +kernel
theorem c1625tlr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tlr.values = true := by
  decide +kernel
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1625tll c1625tlr (by decide +kernel) c1625tll_closed c1625tlr_closed
theorem c1625trl_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625trl.values = true := by
  decide +kernel
theorem c1625trr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625trr.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c1625trl c1625trr (by decide +kernel) c1625trl_closed c1625trr_closed
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 2) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 1119680677
noncomputable def c1626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce0ccccf23fc80ce0304c3200c003c0cf0f32
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1626t⟩
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  decide +kernel
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 553312677
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c80fe030403000f0c0d
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 20521352677
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0400c13c307ccfcf03f00cfc3c007c03c3f3c0003c3c3c00030f00c000f0033c000fc
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cffc03f03cffc0fecfcf800fe000ff303ecc0c8303eccf34300dcc03433cd0c0c83f3e
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 7721432677
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf433c00c033000f00c1
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3fe033cff230c8f3233c80fe
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 9001432677
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1cc07c010c04f0103f003cc0f00f000c3030c3c30fc
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c0fe30c8c3ec3f8fc1ff043c13307cc1cf04c3d
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 20521432677
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c3fc00fe3c0f430320c3f800c103f04003c000c003f000ff0303d
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 2) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 21801432677
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0fec3f80ff30f4c32cf04fc1ff04c3e
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 4015680677
noncomputable def c1633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc03303c3fe03fb0fecff8cf2c0c8c32030403000f3001c30703e
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1633t⟩
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  decide +kernel
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 4655680677
noncomputable def c1634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf23307cc1c0cbc01030403c00c3030c0f30c1
noncomputable def c1634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe30ccc0f0ffb3fec0f80fec3f8ffe
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1634t⟩
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tl.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634tr.values = true := by
  decide +kernel
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 1) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 12591680677
noncomputable def c1635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303fc33003c0fe30fbc3e00cc3c1f3f00c103f003003c003c33f0c32
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1635t⟩
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 1) c1635t.values = true := by
  decide +kernel
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 14127728677
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc320304ccdf33433c3cf003c00c3c30f0f3f3c
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe30ffc3ff3f83fef3c80fe33f8ffe
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 1) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1637M : Machine 4 := unpackMachine4 14127736677
noncomputable def c1637tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62e767d92f26b9d9f64bc62e601d92f26b980764bc001967d92f18b9800048c9ae600012326b98000180000000006008b980001800008000123000600764bc
noncomputable def c1637tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18b9da967d09ae76a59f418b9d9f67d09ae767d9f400065a967d062e601d9f426b980767d062e76a592f26b9da964bc001801d9f4000659f67d0
noncomputable def c1637tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1705600188) c1637tlll c1637tllr
noncomputable def c1637tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b3d8c40003ecf63100196a5a8b58b9da96a2d9ae76a5a8b400659f6a2d62e767da8b58b98076a2d00003b518440020076a2d9ae601da8b66b9d9f6a2d
noncomputable def c1637tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735d2cfb4d03163b52d340c5becfb4d5cd6fb3ed340c5d2cfb4d5cd6000ed340c58ecfb4d0000fb518c400052d46310116000ed357358ecfb4d
noncomputable def c1637tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86832689) c1637tlrl c1637tlrr
noncomputable def c1637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1637tll c1637tlr
noncomputable def c1637trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x62e601c569a6b980715a662e6001d69a6b980075a6001801c569804480003825cd20000e080c5d2d4b4d0316fb52d35735bed4b4d5cd74b52d3400200075a6
noncomputable def c1637trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc4becf8da5cd2fb3e36973480038da03123b3e3697348ecf8da62e76a4569a6b9da915a662e767c569a6b9d9f15a600196a456980c480038da
noncomputable def c1637trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1704924582) c1637trll c1637trlr
noncomputable def c1637trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc580039c75cd6000e71d734d2d48da0116000267d735800099f0312fb52369734bed48da5cd34b3e3680c48ed48da5cd23b523680c4d2d48da
noncomputable def c1637trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc5d2d49c75cd74b5271d7358ed49c70316fb5271d735bed49c703174b3e71d735d2cf9c75cd63b3e71c0c5becf9c75cd6fb3e71c0c58ed49c7
noncomputable def c1637trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53031532999) c1637trrl c1637trrr
noncomputable def c1637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52834400474) c1637trl c1637trr
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594924813133) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16a5acfb0076a5a8fb5076a52cf7d9e3b3c0018000), (unpackWindows 8 3 5 0x9ae6c5cc0062e6b0316022c0020000), c1637t⟩
theorem c1637tlll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlll.values = true := by
  decide +kernel
theorem c1637tllr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tllr.values = true := by
  decide +kernel
theorem c1637tll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1705600188) c1637tlll c1637tllr (by decide +kernel) c1637tlll_closed c1637tllr_closed
theorem c1637tlrl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlrl.values = true := by
  decide +kernel
theorem c1637tlrr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlrr.values = true := by
  decide +kernel
theorem c1637tlr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86832689) c1637tlrl c1637tlrr (by decide +kernel) c1637tlrl_closed c1637tlrr_closed
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1637tll c1637tlr (by decide +kernel) c1637tll_closed c1637tlr_closed
theorem c1637trll_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trll.values = true := by
  decide +kernel
theorem c1637trlr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trlr.values = true := by
  decide +kernel
theorem c1637trl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1704924582) c1637trll c1637trlr (by decide +kernel) c1637trll_closed c1637trlr_closed
theorem c1637trrl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trrl.values = true := by
  decide +kernel
theorem c1637trrr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trrr.values = true := by
  decide +kernel
theorem c1637trr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53031532999) c1637trrl c1637trrr (by decide +kernel) c1637trrl_closed c1637trrr_closed
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52834400474) c1637trl c1637trr (by decide +kernel) c1637trl_closed c1637trr_closed
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594924813133) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 14127808677
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03fbcfd30c8cfe0304ffcfff003c00c3c300ff0cfd
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 14127816677
noncomputable def c1639tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x84eb700fbb9b484eb70000048cbceb70000048c0001000fbb9b4011f900000180addf900000180000000000018084eab00000180bceab00000180000040000048c
noncomputable def c1639tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbceb70007d9ecbceb7eefbb9b4000100007d9ec84eb70007d9ec00010eefbb9b400010db7bb9b484eb7db7bb9b4bceb7db7bb9b484eb7eefbb9b4
noncomputable def c1639tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3323510134651316) c1639tlll c1639tllr
noncomputable def c1639tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1000fbb6cd000001f76d841000006f76d84100000df76d841000040007ddbd84eb70007ddbd0000000fbb8110427500003eadade7500003eadbceb70007ddbd
noncomputable def c1639tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d6f30007ddd584eb7eefbb6cdbceb7eefbb6cd002130007ddd5bceb7db7bb6cdbceb700fbb6cd00010db7bb6cd84eb7db7bb6cd00010eefbb6cd
noncomputable def c1639tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2338347716163277) c1639tlrl c1639tlrr
noncomputable def c1639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12801) c1639tll c1639tlr
noncomputable def c1639trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x427500fbbeddade756f76dedd04275df76deddade75df76dedd042751f76deddade751f76dedd9d6f3eedbddd5002131f77ddd59d6f31f77ddd5042756f76dedd
noncomputable def c1639trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d6f30007daee84eb7000077a6bceb7000077a6002130007daee9d6e9000003820008f00003ee59d6ef00003ee5000890000038200004000077a6
noncomputable def c1639trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3059343876144861) c1639trll c1639trlr
noncomputable def c1639trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9d6ef00000c9f042750000058fade750000058f0008f00000c9f0021300003af69d6f3eedbdaee002131f77daee9d6f31f77daee9d6f300003af6
noncomputable def c1639trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xade7500fbbbf704275df76dbf7ade75df76dbf70427500fbbbf7042756f76dbf7ade7500003bf7042751f76dbf7ade751f76dbf7ade756f76dbf7
noncomputable def c1639trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 73070278622199) c1639trrl c1639trrr
noncomputable def c1639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2284635020014) c1639trl c1639trr
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2284635020757) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x1f77deedbd0007deefbbdb7bb00fbbdf76d6f76d1f76d0000300000), (unpackWindows 11 4 5 0xbceb784eb7ade75042759d6f300213000109d6ef0008f0000400000), c1639t⟩
theorem c1639tlll_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tlll.values = true := by
  decide +kernel
theorem c1639tllr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tllr.values = true := by
  decide +kernel
theorem c1639tll_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3323510134651316) c1639tlll c1639tllr (by decide +kernel) c1639tlll_closed c1639tllr_closed
theorem c1639tlrl_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tlrl.values = true := by
  decide +kernel
theorem c1639tlrr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tlrr.values = true := by
  decide +kernel
theorem c1639tlr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2338347716163277) c1639tlrl c1639tlrr (by decide +kernel) c1639tlrl_closed c1639tlrr_closed
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12801) c1639tll c1639tlr (by decide +kernel) c1639tll_closed c1639tlr_closed
theorem c1639trll_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trll.values = true := by
  decide +kernel
theorem c1639trlr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trlr.values = true := by
  decide +kernel
theorem c1639trl_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3059343876144861) c1639trll c1639trlr (by decide +kernel) c1639trll_closed c1639trlr_closed
theorem c1639trrl_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trrl.values = true := by
  decide +kernel
theorem c1639trrr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trrr.values = true := by
  decide +kernel
theorem c1639trr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 73070278622199) c1639trrl c1639trrr (by decide +kernel) c1639trrl_closed c1639trrr_closed
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2284635020014) c1639trl c1639trr (by decide +kernel) c1639trl_closed c1639trr_closed
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 3) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2284635020757) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 14127824677
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30cbc3c00c3c3000f00c1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 21103680677
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef00c0c100c003c03f0c32
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 21743680677
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ffcfff00c133f3cfc00c003c03f03fc
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfef0f80fe33fbc33
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 21807728677
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cd0f3433c00c033000f00c1
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fc3fe33c8ff203f8c3f
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 21807808677
noncomputable def c1644t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f3c0fc00fe0c3f430320c3f800c103f04003c000c003f000ff000fd
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1644t⟩
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 2) c1644t.values = true := by
  decide +kernel
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 24751680677
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c8f3233c833c00c033000f00c1
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0ff83c330fc0ff
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 24815680677
noncomputable def c1646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe0cff83032003040fc1003f803fc03ff00ff0000c003f0000f00f01
noncomputable def c1646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff00ffc33ff03ffc00ff0c3fc303f00f0c0fc33c0fcf0ff
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1646t⟩
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tl.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tr.values = true := by
  decide +kernel
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 25391680677
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e03043c130c8cfcf3f003c00c03f003f03fc
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffc3333f8ffe0fcc0ff
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 25455680677
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff803f3003f830fe0cff800c103f0403fc000c0003c03ff03032
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff0c0fcf03f003fc03ff
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 2617312677
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe003c0cd30c8c3e00040c100c003c03f03c1
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 15417312677
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304c0103070c1c0f00fc00c303000f30fc
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f80fec3fb0cdcf04fc10334c32
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 825352677
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc103f30fc00c003cc0f00c1
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccf0fe0ccf33330c8c3eff040cdc3340fe
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 2617392677
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1c3070fc00c003c03f3001
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f8c323f040fdc3f4c3e
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 15417392677
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3e03fb0fe03f70fdcf04fc1ff04c32
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 191688677
noncomputable def c1654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe030403000f00cd
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1654t⟩
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  decide +kernel
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 191696677
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30334c3203f80c100c003c000400d
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 191728677
noncomputable def c1656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83c33fc8f3233c80fe0f340c1033403c00c03300cf0c32
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1656t⟩
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  decide +kernel
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 191752677
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0c0c0cd00c003c0304c32
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 191776677
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc30f0f3c33f0c0fe03f70fd30cb0fe
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 14399680677
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80c130cbc32f0f0cfc00c003c30f3cfc
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff33fbcfe0f0ccff
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 447680677
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c333c8ff203f80c130c803c00c03300cf0f32
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 14591680677
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c10c040c13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c303ffcff3ff8cfef3fbc3ef0c8c3e03fbffe
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 8447680677
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80c130c8cfc00c003c0cf0ffc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333c3fef0f80fef3fbffe
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 21247680677
noncomputable def c1663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230f8ffc03043c103f0cfc00c03f000f03fc
noncomputable def c1663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff3ffbffe03f8cfef3f83f3
noncomputable def c1663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1663tl c1663tr
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663tl_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tl.values = true := by
  decide +kernel
theorem c1663tr_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663tr.values = true := by
  decide +kernel
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1663tl c1663tr (by decide +kernel) c1663tl_closed c1663tr_closed
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 831688677
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fcc0fec3fb3f3f3370c1333703c00c003c0304c32
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 831696677
noncomputable def c1665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c3f8c3203f83f333370c1c03400100c003c0307ccd
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1665t⟩
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  decide +kernel
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 831736677
noncomputable def c1666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0fe0ff8cf230c8f323fc8ccd030430d0cf00300cc003c0004fcd
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1666t⟩
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  decide +kernel
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 831776677
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0fe33f7cfd30cb0fe
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 15039680677
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0304c32f0c8cfc00c003cf0f3cfc
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe0fcfcff
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 15167680677
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04c32fff03fc3ff00c133f3c3c03f003c00c03f030f3cfc
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3fffffbcfe3ff80fe30fbc3e33f83f3
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 15231680677
noncomputable def c1670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc320304ffcfff03c1f3f00fc33f0c3c00c003cf0f03fc
noncomputable def c1670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffcffefff8cfef0f80fef3f83f3
noncomputable def c1670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1670tl c1670tr
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670tl_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tl.values = true := by
  decide +kernel
theorem c1670tr_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670tr.values = true := by
  decide +kernel
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1670tl c1670tr (by decide +kernel) c1670tl_closed c1670tr_closed
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 2947104677
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033cf3230c833233c80cd003430d0cf00300cc003c0304032
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 2819184677
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0f20f0c03d00c003c0304c32
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 2947184677
noncomputable def c1673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f433d03f433c00c033000f00c1
noncomputable def c1673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c3f23cc80f233c8ff2
noncomputable def c1673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1673tl c1673tr
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1673t⟩
theorem c1673tl_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tl.values = true := by
  decide +kernel
theorem c1673tr_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673tr.values = true := by
  decide +kernel
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1673tl c1673tr (by decide +kernel) c1673tl_closed c1673tr_closed
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 3459184677
noncomputable def c1674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff403d00c003c030703d
noncomputable def c1674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3cff203c8cf20fc83f3
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1674t⟩
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  decide +kernel
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 2947192677
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403d0cf433c00c033000f00c1
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033cff230c8f3233c80c3
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 4236640677
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c320cc8f320cf00c100c033000f0032
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0c30f0c0cf0c380ce0fc8ff200383ce
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 5827088677
noncomputable def c1677t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c03cf000cc30320c3c8000f03304033c003040330000c03030000f000cd
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1677t⟩
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 2) c1677t.values = true := by
  decide +kernel
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 5827104677
noncomputable def c1678tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c13ccf3f33c00304333c000c03030000f3333c
noncomputable def c1678tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbc3323c3cb0332c0334303200cc8c332
noncomputable def c1678tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1678tll c1678tlr
noncomputable def c1678trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf3ccfcf3ff3cfccf3033cf0cf3333cc3cf3
noncomputable def c1678trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fc0cf0033f00cf3033c33cf
noncomputable def c1678tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c1678trl c1678trr
noncomputable def c1678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1678tl c1678tr
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1678t⟩
theorem c1678tll_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tll.values = true := by
  decide +kernel
theorem c1678tlr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tlr.values = true := by
  decide +kernel
theorem c1678tl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1678tll c1678tlr (by decide +kernel) c1678tll_closed c1678tlr_closed
theorem c1678trl_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trl.values = true := by
  decide +kernel
theorem c1678trr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678trr.values = true := by
  decide +kernel
theorem c1678tr_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c1678trl c1678trr (by decide +kernel) c1678trl_closed c1678trr_closed
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 2) c1678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1678tl c1678tr (by decide +kernel) c1678tl_closed c1678tr_closed
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 6150240677
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3040fcc3f00c1c3c003c00c303003c303c
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cc00f033cc320f073c13f04c0e
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 6153440677
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3001030403c00c00f0c3c00fc
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cc0ecf04fc130c8033
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 6185440677
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3040fcc3f3c01c3c003c00c303003c303c
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3e00cc00f3f07fc1f3043c1cf04c32
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 6188640677
noncomputable def c1682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c100f00fc00c00f0c3c30fc
noncomputable def c1682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc03c0cfc33c03330cbc3230f800f
noncomputable def c1682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1682tl c1682tr
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1682t⟩
theorem c1682tl_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tl.values = true := by
  decide +kernel
theorem c1682tr_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682tr.values = true := by
  decide +kernel
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1682tl c1682tr (by decide +kernel) c1682tl_closed c1682tr_closed
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 6191840677
noncomputable def c1683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0cc00ff0f8c3230f80330304cfcf3f003c00c00f003f03c1
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1683t⟩
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  decide +kernel
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 7683040677
noncomputable def c1684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cf3233c8ff20cf00c100c033000f0c32
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1684t⟩
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  decide +kernel
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 8966240677
noncomputable def c1685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc040fcc3f0301c3c003c00c303003c303c
noncomputable def c1685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc3230380cf0f073c103070c13304fc1
noncomputable def c1685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1685tl c1685tr
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1685t⟩
theorem c1685tl_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tl.values = true := by
  decide +kernel
theorem c1685tr_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685tr.values = true := by
  decide +kernel
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1685tl c1685tr (by decide +kernel) c1685tl_closed c1685tr_closed
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 8969440677
noncomputable def c1686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301c3f30010c0403c00c00f0c3c00fc
noncomputable def c1686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf30c8c0e033f3c103070c10f04fc1
noncomputable def c1686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1686tl c1686tr
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1686t⟩
theorem c1686tl_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tl.values = true := by
  decide +kernel
theorem c1686tr_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686tr.values = true := by
  decide +kernel
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1686tl c1686tr (by decide +kernel) c1686tl_closed c1686tr_closed
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 9036640677
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c0730100f303c00c00f0c3c00fc
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0e330c0cf3f07032c3043c1cf04c32
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 9228640677
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c3f0c010c0403cc0f00f000c3030c3c00fc
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3038cc3c03cfc1c0c83c1c304cc1cf04c32
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 9484640677
noncomputable def c1689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x301cc043fc03f30fccff33f000f30f000c00f00fc033c
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc80f230c8332ccc8fc100c83c103070c1cf07032
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1689tll c1689tlr
noncomputable def c1689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ce3338f0e0c3b30e033800ec03b3f233c83f23fc8c0e
noncomputable def c1689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33ccc30f0c0c3cf38fcec30f3c3
noncomputable def c1689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1689trl c1689trr
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1689t⟩
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tll.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tlr.values = true := by
  decide +kernel
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689trl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trl.values = true := by
  decide +kernel
theorem c1689trr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689trr.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1689trl c1689trr (by decide +kernel) c1689trl_closed c1689trr_closed
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 9548640677
noncomputable def c1690tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c03f0cfc333000c30300cc00f0
noncomputable def c1690tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0073fc00070fc0cf333c03f03fc
noncomputable def c1690tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c1690tlll c1690tllr
noncomputable def c1690tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c10c073013c070c1
noncomputable def c1690tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c8f3203c833200cb03230cb332
noncomputable def c1690tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1690tlrl c1690tlrr
noncomputable def c1690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1690tll c1690tlr
noncomputable def c1690trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc38c0e0c3800e0fcb3f23fcb00e
noncomputable def c1690trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cfce000c3ce033b0ce333b3ce
noncomputable def c1690trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1690trll c1690trlr
noncomputable def c1690trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ccc30f0c0c30c0f3033c0f0c3
noncomputable def c1690trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c1690trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c1690trrl c1690trrr
noncomputable def c1690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1690trl c1690trr
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1690t⟩
theorem c1690tlll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlll.values = true := by
  decide +kernel
theorem c1690tllr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tllr.values = true := by
  decide +kernel
theorem c1690tll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c1690tlll c1690tllr (by decide +kernel) c1690tlll_closed c1690tllr_closed
theorem c1690tlrl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlrl.values = true := by
  decide +kernel
theorem c1690tlrr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlrr.values = true := by
  decide +kernel
theorem c1690tlr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1690tlrl c1690tlrr (by decide +kernel) c1690tlrl_closed c1690tlrr_closed
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1690tll c1690tlr (by decide +kernel) c1690tll_closed c1690tlr_closed
theorem c1690trll_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trll.values = true := by
  decide +kernel
theorem c1690trlr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trlr.values = true := by
  decide +kernel
theorem c1690trl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1690trll c1690trlr (by decide +kernel) c1690trll_closed c1690trlr_closed
theorem c1690trrl_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trrl.values = true := by
  decide +kernel
theorem c1690trrr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trrr.values = true := by
  decide +kernel
theorem c1690trr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c1690trrl c1690trrr (by decide +kernel) c1690trrl_closed c1690trrr_closed
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1690trl c1690trr (by decide +kernel) c1690trl_closed c1690trr_closed
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 1) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 10124640677
noncomputable def c1691tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc33f000c00f0c3c003c
noncomputable def c1691tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8fc100cb032c3043c1cc04f0103073c1
noncomputable def c1691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1691tll c1691tlr
noncomputable def c1691trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3b0ce33383cec038c0ecfc8ff200380ce
noncomputable def c1691trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0fcf3f303cf0f333ccff3
noncomputable def c1691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1691trl c1691trr
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1691t⟩
theorem c1691tll_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tll.values = true := by
  decide +kernel
theorem c1691tlr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tlr.values = true := by
  decide +kernel
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1691tll c1691tlr (by decide +kernel) c1691tll_closed c1691tlr_closed
theorem c1691trl_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691trl.values = true := by
  decide +kernel
theorem c1691trr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691trr.values = true := by
  decide +kernel
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1691trl c1691trr (by decide +kernel) c1691trl_closed c1691trr_closed
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 10188640677
noncomputable def c1692tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc33f000c00f0c3c003c
noncomputable def c1692tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cf04fc100cb0c1cc04f0103043c1
noncomputable def c1692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1692tll c1692tlr
noncomputable def c1692trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce003b00e303b0ce
noncomputable def c1692trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3f3c3cccf30fccff3
noncomputable def c1692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1692trl c1692trr
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1692t⟩
theorem c1692tll_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tll.values = true := by
  decide +kernel
theorem c1692tlr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tlr.values = true := by
  decide +kernel
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1692tll c1692tlr (by decide +kernel) c1692tll_closed c1692tlr_closed
theorem c1692trl_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692trl.values = true := by
  decide +kernel
theorem c1692trr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692trr.values = true := by
  decide +kernel
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1692trl c1692trr (by decide +kernel) c1692trl_closed c1692trr_closed
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 9039840677
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c3f0301cc0403c00c00f0c3c00fc
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303b003033cfc1c3043c1cf04c32
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 9103840677
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c040010c0730100f00fc00c00f0c3c30fc
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303b003033cfc1c3043c1cf04c32
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 1) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 9167840677
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3043c1cc04f0103040fcc3f30f000c00f000f0301
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f003030f0c30038c0e3f0403230c8003
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 9231840677
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf000f003033cc320f073c13f04c0e
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 9423840677
noncomputable def c1697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc32303b0030f073c103070c13304fc1
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1697t⟩
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tl.values = true := by
  decide +kernel
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697tr.values = true := by
  decide +kernel
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 9487840677
noncomputable def c1698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003033c3c130c8c0e03f030100c00f000f00c1
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  decide +kernel
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 9551840677
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cfc00cc323038c0303040010c0403c00c00f003f03c1
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 9743840677
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x301cc040fcc3f0c01c3c003c00c303003c303c
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc32303b0330f073c103070c13304fc1
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 1) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 9807840677
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01c3f0301cc0403c00c00f0c3c00fc
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303b033033cfc1c3043c1cf04c32
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 9871840677
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f03330cfc33ff04c320f073c13f04c0e
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 10063840677
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c070fc0c0730100f303c00c00f0c3c00fc
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc0ec0cc0cfcf04fc1c304cc10f04c32
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 10127840677
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc073fcc3f03fc300703ccfc003cc3c0030c0c00f00fc00fc
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00f3f3b033033cc0e30c8cf2cf070c133043c13f04cce
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 10191840677
noncomputable def c1705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc073fcc3f03fc300703ccfc003cc3c0030c0c00f00fc00fc
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00fc0cccf3033ccce30c8c0ecf070c133043c13f04fce
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1705t⟩
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tl.values = true := by
  decide +kernel
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 8998264677
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1c3f0301cc070f000f3c3000c0c3003c00fc
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00fb03e30fb0cd3334fc10f073c10334c32
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 8998272677
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0730103f30fc30070f000f3c3000c303003c303c
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30c8c3ec03f3c13f04cc103070c10f04ccd
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1708M : Machine 4 := unpackMachine4 8998312677
noncomputable def c1708tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22989d4faa80018753eaa18989d4faa8626201beaa22988007aa8001801beaa2298806faa80018001eaa1898800048c8a6200012322988000180000000006018988000180000800012318988007aa8
noncomputable def c1708tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x60072aa862632abeaa2298caafaa88a62fabeaa00063eafaa86262fabeaa00064aafaa862627abeaa2298c94faa800187abeaa0006494faa86262f53eaa2298bd4faa86263253eaa22989eafaa8
noncomputable def c1708tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1674902184) c1708tllll c1708tlllr
noncomputable def c1708tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1898beb2aa88a627acaaa00063eb2aa800187acaaa1898c952aa88a63254aaa18989eb2aa88a62f54aaa00063d52aa86262f54aaa18989d52aa88a6201caaa00061d52aa88a62754aaa00064952aa8
noncomputable def c1708tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x18f53d351898bd4f4d46262753d352298806f4d40018753d3522989d4f4d4001801bd35189880074d48a62001d352298cab2aa800192acaaa1898cab2aa80018001d351898806f4d4
noncomputable def c1708tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377464359592) c1708tllrl c1708tllrr
noncomputable def c1708tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1690204318376) c1708tlll c1708tllr
noncomputable def c1708tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x229880724d4001801c935189880724d462632abd352298beaf4d400192abd352298caaf4d40018fabd3518989eaf4d48a627abd352298c94f4d40019253d351898c94f4d400187abd351898beaf4d4
noncomputable def c1708tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x64ab24d46262fac9352298beb24d48a627ac93500061eb24d462627ac93500063eb24d462632549352298bd524d4001925493500063d524d4626275493522989d524d46262f549352298c9524d4
noncomputable def c1708tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1641358548) c1708tlrll c1708tlrlr
noncomputable def c1708tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2a55631000157d58c40000e55631000037d58c4000564a631000003d58c400029f5631000039298c400029ea631000157a98c400000ea6118a632ac93500000003201000037a98c40002a4a631
noncomputable def c1708tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x312a92a515314aa4a9450312392a5140c4d5ea9454c5357aa5153148e4a9450312a7aa5140c48dea9454c5237aa5140c480ea9450312000e51531480039454c5203aa515314a9ea945
noncomputable def c1708tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90527281) c1708tlrrl c1708tlrrr
noncomputable def c1708tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1690282173652) c1708tlrl c1708tlrr
noncomputable def c1708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377462904020) c1708tll c1708tlr
noncomputable def c1708trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1314d6559454c52a9565140c4d6559454c523956515314d5f5945031239565140c4aa559454c52a7d65153148df59450312a7d651531480f59454c53592a5140c480f5945031237d65140c4d5f5945
noncomputable def c1708trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13148e4a8be4c5357aa2f80c48e4a8be4c52a7aa2f93148dea8be0312a7aa2f80c4d5ea8be4c5203aa2f931480038be031203aa2f9314800089e4c520000e080c4800089e0312000e2f80c48dea8be
noncomputable def c1708trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829634) c1708trlll c1708trllr
noncomputable def c1708trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1314aa558be4c5239562f80c4aa558be4c5357d62f9314a9f58be031357d62f80c48e558be4c5237d62f931480f58be031237d62f9314d64a8be4c52a92a2f80c4d64a8be031203d62f80c4a9f58be
noncomputable def c1708trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c523929f280c4aa4a7ca4c5357a9f29314a9ea7ca031357a9f280c48e4a7ca4c5237a9f2931480ea7ca031237a9f2931480037ca4c5359562f80c480037ca031203a9f280c4a9ea7ca
noncomputable def c1708trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52838095038) c1708trlrl c1708trlrr
noncomputable def c1708trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52791912638) c1708trll c1708trlr
noncomputable def c1708trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xc4d6557ca0312a955f29314aa557ca03123955f280c4d5f57ca4c5357d5f293148e557ca0312a7d5f280c48df57ca4c5237d5f280c480f57ca03135929f29314d64a7ca4c5203d5f29314a9f57ca
noncomputable def c1708trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19253d49d898c94f5276262f53d49e2989d4f5270018f53d49e298bd4f5270018753d49d898806f5278a6201bd49e29880075270008001d49d8988007527001801bd49d8989d4f527
noncomputable def c1708trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311263512522) c1708trrll c1708trrlr
noncomputable def c1708trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x22989d525270018754949d8989d52527626201c949e298caaf527001801c949e298807252700192abd49d898beaf5278a62fabd49e2989eaf52700187abd49d8989eaf5270018fabd49d898caaf527
noncomputable def c1708trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62632ac949e298cab25278a62fac949c0063eb25276262fac949c0064ab252762627ac949e298c95252700187ac949c00649525276262f54949e298bd525276263254949e2989eb2527
noncomputable def c1708trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1674913063) c1708trrrl c1708trrrr
noncomputable def c1708trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377475487015) c1708trrl c1708trrr
noncomputable def c1708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311217330122) c1708trl c1708trr
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52838050117) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 31 3 5 0x1595552a8e55abeaa7d46fa80f59564fac8f5949527aa475480394aaf7d5e7abe4a7bd4f3a9e01beb252a4a1c9557a94f50dea01d4001c0018000), (unpackWindows 7 3 5 0x114c5898800c4c5206240020000), c1708t⟩
theorem c1708tllll_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tllll.values = true := by
  decide +kernel
theorem c1708tlllr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlllr.values = true := by
  decide +kernel
theorem c1708tlll_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1674902184) c1708tllll c1708tlllr (by decide +kernel) c1708tllll_closed c1708tlllr_closed
theorem c1708tllrl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tllrl.values = true := by
  decide +kernel
theorem c1708tllrr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tllrr.values = true := by
  decide +kernel
theorem c1708tllr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377464359592) c1708tllrl c1708tllrr (by decide +kernel) c1708tllrl_closed c1708tllrr_closed
theorem c1708tll_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1690204318376) c1708tlll c1708tllr (by decide +kernel) c1708tlll_closed c1708tllr_closed
theorem c1708tlrll_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlrll.values = true := by
  decide +kernel
theorem c1708tlrlr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlrlr.values = true := by
  decide +kernel
theorem c1708tlrl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1641358548) c1708tlrll c1708tlrlr (by decide +kernel) c1708tlrll_closed c1708tlrlr_closed
theorem c1708tlrrl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlrrl.values = true := by
  decide +kernel
theorem c1708tlrrr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlrrr.values = true := by
  decide +kernel
theorem c1708tlrr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90527281) c1708tlrrl c1708tlrrr (by decide +kernel) c1708tlrrl_closed c1708tlrrr_closed
theorem c1708tlr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1690282173652) c1708tlrl c1708tlrr (by decide +kernel) c1708tlrl_closed c1708tlrr_closed
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377462904020) c1708tll c1708tlr (by decide +kernel) c1708tll_closed c1708tlr_closed
theorem c1708trlll_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trlll.values = true := by
  decide +kernel
theorem c1708trllr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trllr.values = true := by
  decide +kernel
theorem c1708trll_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829634) c1708trlll c1708trllr (by decide +kernel) c1708trlll_closed c1708trllr_closed
theorem c1708trlrl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trlrl.values = true := by
  decide +kernel
theorem c1708trlrr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trlrr.values = true := by
  decide +kernel
theorem c1708trlr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52838095038) c1708trlrl c1708trlrr (by decide +kernel) c1708trlrl_closed c1708trlrr_closed
theorem c1708trl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52791912638) c1708trll c1708trlr (by decide +kernel) c1708trll_closed c1708trlr_closed
theorem c1708trrll_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trrll.values = true := by
  decide +kernel
theorem c1708trrlr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trrlr.values = true := by
  decide +kernel
theorem c1708trrl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311263512522) c1708trrll c1708trrlr (by decide +kernel) c1708trrll_closed c1708trrlr_closed
theorem c1708trrrl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trrrl.values = true := by
  decide +kernel
theorem c1708trrrr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trrrr.values = true := by
  decide +kernel
theorem c1708trrr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1674913063) c1708trrrl c1708trrrr (by decide +kernel) c1708trrrl_closed c1708trrrr_closed
theorem c1708trr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377475487015) c1708trrl c1708trrr (by decide +kernel) c1708trrl_closed c1708trrr_closed
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311217330122) c1708trl c1708trr (by decide +kernel) c1708trl_closed c1708trr_closed
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52838050117) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 8998384677
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f3cfc0c0403c00c3c3003c00fc
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ff8ffefff8c3e33f7cfd30cbc3e
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 8998392677
noncomputable def c1710tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1e978073aa80018754eaa00060073aa8625e001eaa1e978007aa8625e01ceaa1897800048c7a5e0001231e988000180000000006018988000180000800012300060007aa8
noncomputable def c1710tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x189780074d47a5e001d351e97ceb3aa800193aceaa1897ceb3aa80018001d3500061eb3aa8625e7aceaa1897cd53aa87a5e754eaa00064d53aa87a5f354eaa1e979eb3aa8
noncomputable def c1710tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689966164648) c1710tlll c1710tllr
noncomputable def c1710tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x64eb34d4625f3acd3518979eb34d47a5f354d3500061eb34d47a5e7acd351e979d534d40019354d3500061d534d4625e01cd351e9780734d4625e754d351897cd534d4
noncomputable def c1710tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4bd203aa6f40c48e6a9bd0000a9d58c40005675631031203aa6f4000566a631000003d58c40000e6a6310000000c80400000ea6110000a9a98c40000e75631
noncomputable def c1710tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102334797012) c1710tlrl c1710tlrr
noncomputable def c1710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1611085012) c1710tll c1710tlr
noncomputable def c1710trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f4d6759bd0312000e7152f4aa759bd4bd239d66f40c4aa759bd031359d66f40c480f59bd4bd203d66f40c4d66a9bd0312a9aa6f52f4aa6a9bd4bd359aa6f40c48e759bd
noncomputable def c1710trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f4aa6a7ce031359a9f392f48e6a7ce4bd203a9f380c48e6a7ce0312a9a9f380c480037ce4bd2000df380c4800089e01120000e092f480003824bd200022780c480ea7ce
noncomputable def c1710trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302583065029) c1710trll c1710trlr
noncomputable def c1710trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x60073527625e01cd49d89780075274bd359d5f3800200075277a5e001d49c0c4aa757ce4bd2a9d5f380c48e757ce031203d5f392f480f57ce4bd239d5f380c4d6757ce
noncomputable def c1710trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x625f3acd49de97ceb3527625e7acd49de979eb352700193acd49d897cd535277a5f354d49de979d535270018754d49d8979d535270019354d49c0061eb3527
noncomputable def c1710trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102252746023) c1710trrl c1710trrr
noncomputable def c1710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302673663950) c1710trl c1710trr
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302598166973) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xaceaa9d473a80f59d667ace6a99d5300e759a95350e6a01d4001c0018000), (unpackWindows 7 3 5 0xf4bd897800c4bd206240020000), c1710t⟩
theorem c1710tlll_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tlll.values = true := by
  decide +kernel
theorem c1710tllr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tllr.values = true := by
  decide +kernel
theorem c1710tll_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689966164648) c1710tlll c1710tllr (by decide +kernel) c1710tlll_closed c1710tllr_closed
theorem c1710tlrl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tlrl.values = true := by
  decide +kernel
theorem c1710tlrr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tlrr.values = true := by
  decide +kernel
theorem c1710tlr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102334797012) c1710tlrl c1710tlrr (by decide +kernel) c1710tlrl_closed c1710tlrr_closed
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1611085012) c1710tll c1710tlr (by decide +kernel) c1710tll_closed c1710tlr_closed
theorem c1710trll_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trll.values = true := by
  decide +kernel
theorem c1710trlr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trlr.values = true := by
  decide +kernel
theorem c1710trl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302583065029) c1710trll c1710trlr (by decide +kernel) c1710trll_closed c1710trlr_closed
theorem c1710trrl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trrl.values = true := by
  decide +kernel
theorem c1710trrr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trrr.values = true := by
  decide +kernel
theorem c1710trr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102252746023) c1710trrl c1710trrr (by decide +kernel) c1710trrl_closed c1710trrr_closed
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302673663950) c1710trl c1710trr (by decide +kernel) c1710trl_closed c1710trr_closed
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302598166973) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 9001440677
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc04f01c3f3c010c0403cc0f00f000c3030c3c00fc
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfff04c3230f83c1cf04cc103070c1f304fc1
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 9071840677
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c07f01c3f0301cc0403cc0f00f000c3030c3c00fc
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30c8c3ef00f3c13f07cc1c304cc10f07fc1
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 9135840677
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc070010c0730100f00fc00c00f0c3c30fc
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc3ef00c0cf3f07fc1c3043c1cf04c32
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 9199840677
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f07f01cc04f0103040fcc3f30f000c00f000f0301
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cff00ccc3f30f03e30fb0323f07fc130c8c03
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 9263840677
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f010304301cc04f0100f00fc00c00f0c3c30fc
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33c003c00fc03ff04c320f073c13f04c3e
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 9519840677
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03033c3c130c8c3e03f030100c00f000f00c1
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 9775840677
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf01fc04301c3f3c01cc0403cc0f00f000c3030c3c00fc
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf30c8c3ef0cf3c13f07cc1c304cc10f07fc1
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 9903840677
noncomputable def c1718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33033c3c130c8c3e03f030100c00f000f00c1
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  decide +kernel
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 10031840677
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0cf30f83c130cbc3e0c04cfcf3f003c00c00f003f00c1
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 9724640677
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff030100f00fc00c00f00fc0cfc
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3033c3fe3ffbffe03f8cfe0fc8c3ef0fbcfe
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 10307040677
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff2030cc320cc833c00c003c0304f32
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 10371056677
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c03320330c030d000c0003c003043032
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 2) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 10371072677
noncomputable def c1723t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c00cf00cc800030030c000d00c340001000c0003c003043032
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1723t⟩
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 2) c1723t.values = true := by
  decide +kernel
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 10371088677
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c800d0c3433c00c003c0304332
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 10371096677
noncomputable def c1725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033ccf20cc8f323fc830d030400d0cf00300cc003c0004c32
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1725t⟩
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  decide +kernel
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 10371136677
noncomputable def c1726tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc7c2e8ab898000382000003b1e4800431f0add022a763f10408aed8fc4101160000e0808a8007c314571bdb26f00000003201457003b26f000000001800008000163115c000099c45707db26f000400ecabd
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x46d8f8574571bded93c0041d8f857457003ed93c002000762f4570001d93d15c1f7b64f0000763d00c08a9f6c7e2022bbdb1f8ab89ef7bdb2ae2603ef6cab899f7bdb2022a03b1f880003e17403
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2991847407026) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fb63e1b63cec7ef6c3ed803b00038000), (unpackWindows 5 3 5 0x22b8022a00200020000), c1726t⟩
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tl.values = true := by
  decide +kernel
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2991847407026) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 10371144677
noncomputable def c1727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c803d0cf433c00c003c0304332
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1727t⟩
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  decide +kernel
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 10371152677
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33d0c0c8033d30304c03dc0cf4c00100304003c000c30030c00f300c1
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cf3330c3cc3cf30f30c30330f3003c0cc8c3320c30f0cc3
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 10371176677
noncomputable def c1729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80c330c803d0cf433c00c003c0304332
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1729t⟩
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  decide +kernel
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 10441440677
noncomputable def c1730t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c030e0330c3032000c0003c003040332
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1730t⟩
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 2) c1730t.values = true := by
  decide +kernel
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 10457440677
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033c00e33c8ff20c383320304c320cf00300cc003c0004f32
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 10473440677
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9e2203ef6c800031f4ba29e22001f6ca78880003820227b63f1440458000382000003b1e480898007c3144f1bdb22f0000000320144f003b22f000000001800008000163113c000089c44f07db22f00899d8fc51
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x46d8fa4f44f1bded91c0041d8fa4f44f003ed91c002000762f44f0001d91d13c1f7b6470000763d00c0899f6c7e20227bdb1f8800431f49de9e23bdef6c800400ec9be022603b1f880003e97403
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2716734045618) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fb63e9b63cec7ef6c3ed803b00038000), (unpackWindows 5 3 5 0x2278022600200020000), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 2) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2716734045618) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 10489440677
noncomputable def c1733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0cf8ff200f80c33cc8c320cc833c00c003c0304cf2
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1733t⟩
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  decide +kernel
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 10627040677
noncomputable def c1734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf2030c0c130c803c00c03300cf0332
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1734t⟩
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  decide +kernel
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 10694240677
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc30400c10c304ccfc303f00cfc00c04c03c333c0003c303c00030300c000f0033c000fc
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333cc0cf0333c0cc30cc3b330e0033c300e0cccb3332cc0c833c1ccf04303200ccb300e
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 2) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 10703840677
noncomputable def c1736tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f0003c300f000fc303c00cf0000c0c030003c0ccf0
noncomputable def c1736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c1ccc0400c10c3040301333f03001cc0043301
noncomputable def c1736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c1736tll c1736tlr
noncomputable def c1736trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300e0cccb33320c03b30320cf0733c10c0c80332
noncomputable def c1736trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0033cc0cf0333c0cc3ccc38c0033030cccc3
noncomputable def c1736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1736trl c1736trr
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1736t⟩
theorem c1736tll_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tll.values = true := by
  decide +kernel
theorem c1736tlr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tlr.values = true := by
  decide +kernel
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c1736tll c1736tlr (by decide +kernel) c1736tll_closed c1736tlr_closed
theorem c1736trl_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736trl.values = true := by
  decide +kernel
theorem c1736trr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736trr.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1736trl c1736trr (by decide +kernel) c1736trl_closed c1736trr_closed
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 2) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 10729440677
noncomputable def c1737tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x32010001001dd35ec0001074f135ec041bcfffeeacc041bc3ffeeacc82efc3ffeeacc82efcfffeeacc041bc01feeacc0000474f13da0041bc000eeacc82efc00000a9c0000000000180000040000058c0000401dd3da082efc01feeacc
noncomputable def c1737tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x8379500007fba000103ba786ae00010fba786ae5df950000038204177ffdd3e610008b0000038200000000ee992041773fdd3e610020d01dd3e610020d3fdd3e61000009e27b811000009e268201000003ba7b8110417700007e390020dffdd3e61
noncomputable def c1737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1000768001) c1737tll c1737tlr
noncomputable def c1737trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x20dfffee9f20020d3ffee9f2041773ffee9f204177000ee9f20020b000eebce0020bfba78bce0020d01fee9f25df95ffffffba5df953fffffba83795ffffffba5df9501ffffba5df95000fffba8379501ffffba837953fffffba00000fba789c2
noncomputable def c1737trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x20bffdd3c5f82efcfffff7570020b01dd3c5f82efc3ffff75782efc01fff757041bc3ffff757041bcfffff757041bc000ff75700010ffdd3c3782efc00007757000040000772f0000001dd34030000074f13403000103fdd3c37041bc01fff757
noncomputable def c1737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 71983651809778) c1737trl c1737trr
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2312912904388538) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xfffff3ffff01fff000fffba7874f13ffdd33fdd301dd3fffee3ffee01fee000ee0000700000), (unpackWindows 8 4 5 0x82efc041bc04177000100020d0020b0000400000), c1737t⟩
theorem c1737tll_closed : every (GhostNGram.checkLocal c1737M c1737S 3) c1737tll.values = true := by
  decide +kernel
theorem c1737tlr_closed : every (GhostNGram.checkLocal c1737M c1737S 3) c1737tlr.values = true := by
  decide +kernel
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 3) c1737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1000768001) c1737tll c1737tlr (by decide +kernel) c1737tll_closed c1737tlr_closed
theorem c1737trl_closed : every (GhostNGram.checkLocal c1737M c1737S 3) c1737trl.values = true := by
  decide +kernel
theorem c1737trr_closed : every (GhostNGram.checkLocal c1737M c1737S 3) c1737trr.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 3) c1737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 71983651809778) c1737trl c1737trr (by decide +kernel) c1737trl_closed c1737trr_closed
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 3) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2312912904388538) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 10732640677
noncomputable def c1738tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc040fc0ff003c00c00f00fc033c
noncomputable def c1738tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c83320f04c32f0c8f32
noncomputable def c1738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1738tll c1738tlr
noncomputable def c1738trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33f833effc8c3ef0f8f3e
noncomputable def c1738trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccffff80c3033fccf
noncomputable def c1738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1738trl c1738trr
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738tll_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tll.values = true := by
  decide +kernel
theorem c1738tlr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tlr.values = true := by
  decide +kernel
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1738tll c1738tlr (by decide +kernel) c1738tll_closed c1738tlr_closed
theorem c1738trl_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trl.values = true := by
  decide +kernel
theorem c1738trr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738trr.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1738trl c1738trr (by decide +kernel) c1738trl_closed c1738trr_closed
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 10953440677
noncomputable def c1739tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fccccf0f33c003f3003c000c30030000f0333c
noncomputable def c1739tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033230f04303200cc803c10030700c13030703c1
noncomputable def c1739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49153) c1739tll c1739tlr
noncomputable def c1739trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf333c383f0ecfc380f0e3c3cbf0f20c03b0f0e
noncomputable def c1739trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3c33cfccf3c00cf333cc3cf3cf3cf00cf
noncomputable def c1739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1739trl c1739trr
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1739t⟩
theorem c1739tll_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tll.values = true := by
  decide +kernel
theorem c1739tlr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tlr.values = true := by
  decide +kernel
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49153) c1739tll c1739tlr (by decide +kernel) c1739tll_closed c1739tlr_closed
theorem c1739trl_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739trl.values = true := by
  decide +kernel
theorem c1739trr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739trr.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1739trl c1739trr (by decide +kernel) c1739trl_closed c1739trr_closed
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 2) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 10966240677
noncomputable def c1740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0c83320cf0f3c00c003c30f00c1
noncomputable def c1740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cfffc830e33cbcf23fc80f3
noncomputable def c1740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1740tl c1740tr
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1740t⟩
theorem c1740tl_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tl.values = true := by
  decide +kernel
theorem c1740tr_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740tr.values = true := by
  decide +kernel
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1740tl c1740tr (by decide +kernel) c1740tl_closed c1740tr_closed
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 10969440677
noncomputable def c1741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc80010304c3230f033c00c033000f0f3c
noncomputable def c1741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0f3033cccf3fcbff2fcc8cf2f3c830e
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1741t⟩
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tl.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741tr.values = true := by
  decide +kernel
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1742M : Machine 4 := unpackMachine4 10985440677
noncomputable def c1742tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdf1bc01feeacc00009000eeaccdf1bc000eeacce56f00000058c0000000000180e56e400000180000040000058c000099e278a9c
noncomputable def c1742tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x32010037c74f13afcdf2b700000201e56fcfffeeaccdf1bc3ffeeacce56fc3ffeeaccdf1bcfffeeacc0037c00007afc
noncomputable def c1742tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 4036290039179980) c1742tlll c1742tllr
noncomputable def c1742tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8b0000038206f8dffdd3e61df2b7ffdd3e6106f8d3fdd3e610001b000ffe390001b9e27fe3906f8d01dd3e61df2b73fdd3e61
noncomputable def c1742tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xe3795000fffba0013500007fbae379500007fba0000001feeda6000009e27838200000000ee99206f9500000b9e00000c4feeda6
noncomputable def c1742tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3058888593113986) c1742tlrl c1742tlrr
noncomputable def c1742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3926042490189841) c1742tll c1742tlr
noncomputable def c1742trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6f95fba78bceadf95ffffffbadf2b7000ee9c2adf953fffffbae379501ffffbaadf9501ffffbae37953fffffbae3795ffffffba
noncomputable def c1742trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1bfba789f206f8dfffee9f2df2b7fffee9f206f8d3ffee9f20037cfba786d60013574f13fe206f8d01fee9f2df2b73ffee9f2
noncomputable def c1742trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3832111662806) c1742trll c1742trlr
noncomputable def c1742trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x99e27f75700009000ff757df1bc000ff7570037c3fdd3c370000001dd3483000040000772fe56f00000772f0037cffdd3c37
noncomputable def c1742trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x74f13c6f06f9501dd3c5f06f95ffdd3c5fdf1bcfffff757e56fc01fff757df1bc3ffff757e56fc3ffff757e56fcfffff757
noncomputable def c1742trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3924964486936407) c1742trrl c1742trrr
noncomputable def c1742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3304092803) c1742trl c1742trr
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3060580811276218) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 4 5 0xfffff3ffff01fff9e27f000ff9e278fba7874f13ffdd33fdd301dd3fffee3ffee01fee000ee0000700000), (unpackWindows 11 4 5 0x37ce56fcdf1bc0001bdf2b706f95e56f006f8d000090000400000), c1742t⟩
theorem c1742tlll_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tlll.values = true := by
  decide +kernel
theorem c1742tllr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tllr.values = true := by
  decide +kernel
theorem c1742tll_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 4036290039179980) c1742tlll c1742tllr (by decide +kernel) c1742tlll_closed c1742tllr_closed
theorem c1742tlrl_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tlrl.values = true := by
  decide +kernel
theorem c1742tlrr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tlrr.values = true := by
  decide +kernel
theorem c1742tlr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3058888593113986) c1742tlrl c1742tlrr (by decide +kernel) c1742tlrl_closed c1742tlrr_closed
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3926042490189841) c1742tll c1742tlr (by decide +kernel) c1742tll_closed c1742tlr_closed
theorem c1742trll_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trll.values = true := by
  decide +kernel
theorem c1742trlr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trlr.values = true := by
  decide +kernel
theorem c1742trl_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3832111662806) c1742trll c1742trlr (by decide +kernel) c1742trll_closed c1742trlr_closed
theorem c1742trrl_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trrl.values = true := by
  decide +kernel
theorem c1742trrr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trrr.values = true := by
  decide +kernel
theorem c1742trr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3924964486936407) c1742trrl c1742trrr (by decide +kernel) c1742trrl_closed c1742trrr_closed
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3304092803) c1742trl c1742trr (by decide +kernel) c1742trl_closed c1742trr_closed
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 3) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3060580811276218) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 10998240677
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8f3230c80c10f07c3203f033c3cf003c00c00f030f03fc
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033cffe03ccccf3cf8c3e0cf8ff233cbcf2ffc8cfe
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 11001440677
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c32f0c83320cf0f3c00c003c30f00c1
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0cf333c3cfffc833e33cbcf23fc80f3
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 11011056677
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303200cc8f30d0cc37330dfcc3700c130307003c000c0003c00307c0c1
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfcf3ccfcf3ff3ccccf3f33cc0cf330ccbc332c33cc3cf3
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 2) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 11011072677
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc343032cc307300d0cc37300100304003c000c0c030300f030c1
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333cccf30033cc0cf300ccc0f300cc83332cccc80cf3
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 2) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 11011096677
noncomputable def c1747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340c1003433c00c033000f0001
noncomputable def c1747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0f3033ccf230c83323cc8ff2
noncomputable def c1747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1747tl c1747tr
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1747t⟩
theorem c1747tl_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tl.values = true := by
  decide +kernel
theorem c1747tr_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747tr.values = true := by
  decide +kernel
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1747tl c1747tr (by decide +kernel) c1747tl_closed c1747tr_closed
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 11081440677
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3320cc3b03320c0c8033230ccb00c130307003c000c0003c00307c0c1
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfcf3ccfcf3ff3ccccf3f33cc0cf33cc3bf30ec33cc3cf3
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 2) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 11113440677
noncomputable def c1749tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x266001f0c40999d8fc514cf1bdb22f017c6f6c8bc0000000c80417c00ec8bc4cf07db22f133c000089c00000000600002000058c4cf003b22f017c1f6c8bc
noncomputable def c1749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f888007db29e2203ef6c8004b1f499e0000c7d2e9a7888007db29e220000e0800031f43820267b63f14400bed8fc5101160000e0800000ec792
noncomputable def c1749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3118005329) c1749tll c1749tlr
noncomputable def c1749trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xbef6c7e20000fa1d20c0999f6c7e2002e7db1f88099ef6c7e2be23bdef6c800480ec9be9e227def6caf889f7bdb29e23bdef6c809980ec7e2
noncomputable def c1749trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ed8fa4f0001b63e97d33c6f7b64705f1bded91c0049d8fa4f05f003ed91d33c1f7b6470008001d8bd33c00076474cf003ed91c17c1f7b647
noncomputable def c1749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 30995587) c1749trl c1749trr
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3266457877938) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdecfbd80fb63e9b63cec7ef6c3ed803b00038000), (unpackWindows 7 3 5 0xbe133c0017026600240020000), c1749t⟩
theorem c1749tll_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tll.values = true := by
  decide +kernel
theorem c1749tlr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tlr.values = true := by
  decide +kernel
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3118005329) c1749tll c1749tlr (by decide +kernel) c1749tll_closed c1749tlr_closed
theorem c1749trl_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trl.values = true := by
  decide +kernel
theorem c1749trr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749trr.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 30995587) c1749trl c1749trr (by decide +kernel) c1749trl_closed c1749trr_closed
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 2) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3266457877938) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 11145440677
noncomputable def c1750tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc001c00f000fcc03f300f0000c30030003c0003c
noncomputable def c1750tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0403c1c0f0700c1c0c04c30100304c0c1
noncomputable def c1750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c1750tll c1750tlr
noncomputable def c1750trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03b0c0e33038300e00ccb033230cc80c0e
noncomputable def c1750trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033cf30f0033c330fc33ccccf30f3cf330f
noncomputable def c1750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1750trl c1750trr
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1750t⟩
theorem c1750tll_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tll.values = true := by
  decide +kernel
theorem c1750tlr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tlr.values = true := by
  decide +kernel
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c1750tll c1750tlr (by decide +kernel) c1750tll_closed c1750tlr_closed
theorem c1750trl_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750trl.values = true := by
  decide +kernel
theorem c1750trr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750trr.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1750trl c1750trr (by decide +kernel) c1750trl_closed c1750trr_closed
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 2) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 11161440677
noncomputable def c1751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c130c833c00c033000f0001
noncomputable def c1751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f033c0f333c8ff20038c0f
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1751t⟩
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tl.values = true := by
  decide +kernel
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751tr.values = true := by
  decide +kernel
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 1) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 11177440677
noncomputable def c1752tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x40b5e00078ce5531d40d8000073954c7503600078ce553102d740000000b0c0000000000000c0102d7100000003000000040000002c30001d8000001df38
noncomputable def c1752tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x31004001d40e4da4cb7c7502d70000001004001d80e4da4df6840b5e01e38ce5531d40d8238e33954c40b5e08e38ce5530001d4000001cb7c
noncomputable def c1752tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2107922152571508044) c1752tlll c1752tllr
noncomputable def c1752tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d0001df420407503638ce4e0697502d78e339381a407503478ce4e06900001d0001ce818400007536936a06101d40d00739381a5d40b5c78ce4e069
noncomputable def c1752tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x7501ce4da34b800000001ce61d26000000693698749800000000073931200010b0000001c08b5d02c0000007020000004da4da1c0807502c00000171e
noncomputable def c1752tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8054828945537) c1752tlrl c1752tlrr
noncomputable def c1752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2107884461847793681) c1752tll c1752tlr
noncomputable def c1752trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x40d8158e38e38ce903605478e38e33a2d78151e38e38ce903605401e38e33a40d8150000078ce903605400078e33a2d78150001e38ce8b5e05401e38e33a
noncomputable def c1752trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x7502d78e38ce4e09d40b5c78e33938201d40d8e38ce4e0807503401e3393827502d70001ce4d0800007633936934201d40b8ce4da5d3807503478e339382
noncomputable def c1752trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 819098107374003002) c1752trll c1752trlr
noncomputable def c1752trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x7503600001e3395c001d4238ce4da370000090001ce613d02d74000001ce2f000000007393240c00002536936981f00000400000738bc001d4078ce4da37
noncomputable def c1752trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x39369369dc07502c01ce4da5f01d40b8e3393697dd40d8238e38ce5740b5e00078e3395dd40d8078e38ce5740b5e01e38e3395d02d78238e38ce57
noncomputable def c1752trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2107922120628031063) c1752trrl c1752trrr
noncomputable def c1752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 112971598083) c1752trl c1752trr
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 514722725530926) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 6 0x8e38e31e38e30078e30001e34da4da8ce4da3936938e33931e33930073938e38ce1e38ce0078ce0001ce000007000000), (unpackWindows 10 4 6 0x40b5e075036000001d7502d700075040b5d001d40d01d40b000004000000), c1752t⟩
theorem c1752tlll_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tlll.values = true := by
  decide +kernel
theorem c1752tllr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tllr.values = true := by
  decide +kernel
theorem c1752tll_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2107922152571508044) c1752tlll c1752tllr (by decide +kernel) c1752tlll_closed c1752tllr_closed
theorem c1752tlrl_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tlrl.values = true := by
  decide +kernel
theorem c1752tlrr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tlrr.values = true := by
  decide +kernel
theorem c1752tlr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8054828945537) c1752tlrl c1752tlrr (by decide +kernel) c1752tlrl_closed c1752tlrr_closed
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2107884461847793681) c1752tll c1752tlr (by decide +kernel) c1752tll_closed c1752tlr_closed
theorem c1752trll_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trll.values = true := by
  decide +kernel
theorem c1752trlr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trlr.values = true := by
  decide +kernel
theorem c1752trl_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 819098107374003002) c1752trll c1752trlr (by decide +kernel) c1752trll_closed c1752trlr_closed
theorem c1752trrl_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trrl.values = true := by
  decide +kernel
theorem c1752trrr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trrr.values = true := by
  decide +kernel
theorem c1752trr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2107922120628031063) c1752trrl c1752trrr (by decide +kernel) c1752trrl_closed c1752trrr_closed
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 112971598083) c1752trl c1752trr (by decide +kernel) c1752trl_closed c1752trr_closed
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 3) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 514722725530926) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 11193440677
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3c0cf03ccff200f8c0f3cc8c320cc833c00c003c0304cf2
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 11270240677
noncomputable def c1754tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fc333f0c33c000f0c03c33cf003f030fc0c0f0000c0c030333c0cff0
noncomputable def c1754tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0c83fc1ccf040fc1cff0430c1cc304cffc30ff00ffc0030433c1
noncomputable def c1754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1754tll c1754tlr
noncomputable def c1754trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cecc33b330ecffcb300ecfc3b30f2cf3c83f320cccb3332cfccb33f2
noncomputable def c1754trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf3033c0ccf3333f3fce033cf33cecf33833ce0ff3800cf
noncomputable def c1754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1754trl c1754trr
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1754t⟩
theorem c1754tll_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tll.values = true := by
  decide +kernel
theorem c1754tlr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tlr.values = true := by
  decide +kernel
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1754tll c1754tlr (by decide +kernel) c1754tll_closed c1754tlr_closed
theorem c1754trl_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trl.values = true := by
  decide +kernel
theorem c1754trr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754trr.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1754trl c1754trr (by decide +kernel) c1754trl_closed c1754trr_closed
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 2) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 11279840677
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c32003040fc10c0c80c3c000c003f0000f003fc
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3303cc30f0033c0cf30ccc830ce0f338c00f
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 2) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 11308640677
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f32f0c8332fcc83c10ff00c10cf00300fc003c03f0c32
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf03cc0cff33cffe33fbcfe3cf8c3ef0f833efcfbffe
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 11334240677
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c1cc30403c1003040cfc333f030c1003f0003c300f0c0f0000c0c030333c0c0fc
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033f330e033ccc0cfcc03b33320c03803320c0cb30320ccc8330e
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 2) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 11343840677
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33032ccf04303200f0430c1cc30433c1333f0c0fc033f0c03c000c0003c003f000c1
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c0cf3333ccc0cf300cc330eccc38300e0cccb3332cc038c0f3
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 11369440677
noncomputable def c1759tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x3201000003ba29201011baef7ae9c4011ba3f7ae9c4266ba3f7ae9c4266baef7ae9c4011ba01fae9c400004746d1ca4011ba000ee9c4266ba0000099c0000000000180000040000058c0000401dd1ca4266ba01fae9c4
noncomputable def c1759tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xcd753000fdeba2375301fbdeba2375300007eba00000000ee89200000eba3689223753000fdeba0008b000003820008def5d1d5901335ef5d1d590008d3f5d1d590133500007d390008d01dd1d59013353f5d1d59cd75300000382
noncomputable def c1759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2376241665) c1759tll c1759tlr
noncomputable def c1759trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x8def7ae8ea01335ef7ae8ea0008d3f7ae8ea01335000ee8ea0008d01fae8ea013353f7ae8ea000043ba366e600099000eeac600099eba36ac623753ef7bdeba237533f7bdebacd7533f7bdebacd753ef7bdeba00004eba366e6
noncomputable def c1759trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x9901dd1b5700099ef5d1b57011baef7bd74f011ba3f7bd74f266ba3f7bd74f266baef7bd74f011ba01fbd74f266ba0000774f011ba000fd74f000043f5d1b3700000746d1483000040000772f00004ef5d1b37266ba01fbd74f
noncomputable def c1759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 31265923) c1759trl c1759trr
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3614451236069050) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0xef7bd3f7bd01fbd000fdeba36746d1ef5d13f5d101dd1ef7ae3f7ae01fae000ee0000700000), (unpackWindows 7 4 5 0x266ba011ba00099013350008d0000400000), c1759t⟩
theorem c1759tll_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759tll.values = true := by
  decide +kernel
theorem c1759tlr_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759tlr.values = true := by
  decide +kernel
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2376241665) c1759tll c1759tlr (by decide +kernel) c1759tll_closed c1759tlr_closed
theorem c1759trl_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759trl.values = true := by
  decide +kernel
theorem c1759trr_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759trr.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 31265923) c1759trl c1759trr (by decide +kernel) c1759trl_closed c1759trr_closed
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 3) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3614451236069050) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 11372640677
noncomputable def c1760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcbcf23fcbf320cc8f3233c8c3203043c103f003000f033c0ff3c32
noncomputable def c1760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0f3033fccf3ff8cfef3f8f3ef0f833efcfbffe
noncomputable def c1760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1760tl c1760tr
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1760t⟩
theorem c1760tl_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tl.values = true := by
  decide +kernel
theorem c1760tr_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760tr.values = true := by
  decide +kernel
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1760tl c1760tr (by decide +kernel) c1760tl_closed c1760tr_closed
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 11593440677
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3001030403c00c00f0c3c00fc
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc0cf03033cc0ecf04fc130c8303
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 11625440677
noncomputable def c1762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc1c3f3c01030403cc0f00f000c3030c3c00fc
noncomputable def c1762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfcc0cf03fc0cc3230f8fc10f073c1ff04303
noncomputable def c1762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1762tl c1762tr
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1762t⟩
theorem c1762tl_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tl.values = true := by
  decide +kernel
theorem c1762tr_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762tr.values = true := by
  decide +kernel
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1762tl c1762tr (by decide +kernel) c1762tl_closed c1762tr_closed
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 11651040677
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0c0cf030403000f0c32
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 11907040677
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc83030304c3200c003c0cf0f32
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 11971040677
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3cff23cc8cf20c0c001030403c00c03300cf0c32
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 12227056677
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333033c0cd0f34c3200040c100c0cf000f000d
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 12227088677
noncomputable def c1767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0ccc0cf33c8c323cc8ff2030403c0cf0cf000c03303fc03cd
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1767t⟩
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  decide +kernel
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 12227104677
noncomputable def c1768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc320334f3c03043cd30f0ff000f0f3000c0c3033c033c
noncomputable def c1768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf033c0f30c3cccf00ccff2ffc8cf23ccbf32f3c8333
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  decide +kernel
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 12227136677
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf307c3d03070c1330403cc0f0cf000c3030f3c3c01
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cfccccf33fccfffd30cb3fdf3f43fd3ff4333
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 12291040677
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3ccc333cccff33f3070c1330703c00c003c0304c32
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 12550240677
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30730c1333f0c0fc033f000c1300f0ccf0000f0c0f0000c0c030033c000fc
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3033c3333ccc380333ccccc300ecc03830320cf0733c1cc0c8330e
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 12585440677
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2266001e8a53198007a290000000c8053189d4d8cc8c62753633000029a32010112753633133a000079c8ce80001e70002000048c000000006000001d4d180000875352308989d4d8cc
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x131980ea6d38c6603a9b4e33a000753f0008001d49d33a000753f226603a9b4d31880ea9b68c6203aa6d804480ea9b601120000e0a7478000382226203aa6d800000ea693
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412026821161) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3a9a03a80038000), (unpackWindows 11 3 5 0x119d133a46334c6644ce318a631226202240020000), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 2) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412026821161) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 12588640677
noncomputable def c1773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320ff00c10f0433c00c00f000f00fc
noncomputable def c1773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3effc8c3ef0fbcf23ccbf3233c8ff2
noncomputable def c1773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1773tll c1773tlr
noncomputable def c1773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ccc00f303fffe33fbcfe3ff8033
noncomputable def c1773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3c3ff0f033fccf
noncomputable def c1773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 783) c1773trl c1773trr
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773tll_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tll.values = true := by
  decide +kernel
theorem c1773tlr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tlr.values = true := by
  decide +kernel
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1773tll c1773tlr (by decide +kernel) c1773tll_closed c1773tlr_closed
theorem c1773trl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trl.values = true := by
  decide +kernel
theorem c1773trr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773trr.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 783) c1773trl c1773trr (by decide +kernel) c1773trl_closed c1773trr_closed
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 12591840677
noncomputable def c1774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff033c00c00f000f00fc
noncomputable def c1774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3fc8c3ef0f8f3203043c130c8cf2
noncomputable def c1774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1774tll c1774tlr
noncomputable def c1774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc333fccfffe33fbcfe3ff8033
noncomputable def c1774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033fccf0f3cf0f003cc0ff03ff0f
noncomputable def c1774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1774trl c1774trr
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774tll_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tll.values = true := by
  decide +kernel
theorem c1774tlr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tlr.values = true := by
  decide +kernel
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1774tll c1774tlr (by decide +kernel) c1774tll_closed c1774tlr_closed
theorem c1774trl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trl.values = true := by
  decide +kernel
theorem c1774trr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774trr.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1774trl c1774trr (by decide +kernel) c1774trl_closed c1774trr_closed
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 12611040677
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3ccf23fc83330304c3200c003c0cf0f32
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 15939064677
noncomputable def c1776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff0cfcc32330f33f30370c1330703c00c003c0307032
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1776t⟩
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  decide +kernel
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 15875072677
noncomputable def c1777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30cb003030403000f0c0d
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1777t⟩
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  decide +kernel
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 16387072677
noncomputable def c1778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f34c32c0cc0c100c0cf000f0c0d
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1778t⟩
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  decide +kernel
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 16515072677
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03070c1330703c00c303000f0c01
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f30c8cf2c0cc0ff
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 16579072677
noncomputable def c1780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03070c1330703c00c303000f0c01
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f30cb03333cc0ff
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1780t⟩
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 16678312677
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8c3e30cbc3233c80c1333403c00c3c30f0f3ccd
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f33fbcfe0cfc0ff
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 16678384677
noncomputable def c1782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3ffbffef0f8c3230f83fe33f7cfc030403c00c3c3033f3cfd
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1782t⟩
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  decide +kernel
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 16678392677
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233f7cfd30cbc3c00c3c3000f00c1
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0f8cfef3f8cff
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 18371088677
noncomputable def c1784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc0d00c003c0304c32
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1784t⟩
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  decide +kernel
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 18371192677
noncomputable def c1785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3d00c003c0304c32
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1785t⟩
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  decide +kernel
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 18454240677
noncomputable def c1786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200c003c0304c0e
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1786t⟩
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  decide +kernel
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 18486240677
noncomputable def c1787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc0c100c003c03f0c32
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1787t⟩
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  decide +kernel
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 18627088677
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80c13337ccd0cf0f3c00c3c3000f3f3c
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3cbc3330fccff
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 18627096677
noncomputable def c1789tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76b1a5c46dea3c69710007471a5c46deb1c69711b7a800058c00000000601b748000180000800016300070f1a5c4
noncomputable def c1789tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8db8003c256debac6a3a0000000320100018d69c45b7ac71a8e8001c3c6a3a1b7a8f1a8e8001d1c6a3a00076b1a8e8
noncomputable def c1789tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888421520836) c1789tlll c1789tllr
noncomputable def c1789tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x76b1ad35001d1c6b4d5b7ac71ad350009ac6b4d5b7a8f1ad35ab6e000f0940020f1ad35001c3c6b4d4002471ad35
noncomputable def c1789tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x468078d5d236f8d6b155cdbe35ac55ab6f8d6b155cdbe351c5500018d45ce4000635a739236f8d47156adbe351c55
noncomputable def c1789tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1888421522741) c1789tlrl c1789tlrr
noncomputable def c1789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983066946597) c1789tll c1789tlr
noncomputable def c1789trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f558000382039bad63576f56eb58d5d01160000e0af56ea38d5dbd5a01e3574046ea38d5d039ba8e3574046eb58d5d
noncomputable def c1789trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f568000b9f236e000120eadb8000483011a0002e7c0e5eb589eabd5601e27a80e5ea389eabd57a8e27aaf55eb589ea
noncomputable def c1789trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61606431210) c1789trll c1789trlr
noncomputable def c1789trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f568078bcf001dac4dabdb7aeb136af039a01e2f3c00747136af6dea001dabc0070f136af6dea3c4dabdb7ac7136af
noncomputable def c1789trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2adbe35aae3736f8d46b8eadbe351ae3736f8d6ab8dcdb8003ae3bd5ba8e2f3c0e6eb58bcfbd5bad62f3eadb8003ae3
noncomputable def c1789trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61985754063) c1789trrl c1789trrr
noncomputable def c1789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536901295) c1789trl c1789trr
noncomputable def c1789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61874867549) c1789tl c1789tr
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x31ad6b1a8e343c6b5ac6a3800f18d440018000), (unpackWindows 10 3 5 0x2adbb9b7236edbd40075ead039a02340020000), c1789t⟩
theorem c1789tlll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlll.values = true := by
  decide +kernel
theorem c1789tllr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tllr.values = true := by
  decide +kernel
theorem c1789tll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888421520836) c1789tlll c1789tllr (by decide +kernel) c1789tlll_closed c1789tllr_closed
theorem c1789tlrl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlrl.values = true := by
  decide +kernel
theorem c1789tlrr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlrr.values = true := by
  decide +kernel
theorem c1789tlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1888421522741) c1789tlrl c1789tlrr (by decide +kernel) c1789tlrl_closed c1789tlrr_closed
theorem c1789tl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983066946597) c1789tll c1789tlr (by decide +kernel) c1789tll_closed c1789tlr_closed
theorem c1789trll_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trll.values = true := by
  decide +kernel
theorem c1789trlr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trlr.values = true := by
  decide +kernel
theorem c1789trl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61606431210) c1789trll c1789trlr (by decide +kernel) c1789trll_closed c1789trlr_closed
theorem c1789trrl_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trrl.values = true := by
  decide +kernel
theorem c1789trrr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trrr.values = true := by
  decide +kernel
theorem c1789trr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61985754063) c1789trrl c1789trrr (by decide +kernel) c1789trrl_closed c1789trrr_closed
theorem c1789tr_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536901295) c1789trl c1789trr (by decide +kernel) c1789trl_closed c1789trr_closed
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 2) c1789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61874867549) c1789tl c1789tr (by decide +kernel) c1789tl_closed c1789tr_closed
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 18627112677
noncomputable def c1790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfccd30cbc32f0f00c100c3c3000f0ccd
noncomputable def c1790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffcfc0ff33fc33ff3ccc3ff0fcf3f
noncomputable def c1790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1790tl c1790tr
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1790t⟩
theorem c1790tl_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tl.values = true := by
  decide +kernel
theorem c1790tr_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790tr.values = true := by
  decide +kernel
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1790tl c1790tr (by decide +kernel) c1790tl_closed c1790tr_closed
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 18627192677
noncomputable def c1791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc33f3f4c320304030f0c003c33f4c3f
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1791t⟩
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  decide +kernel
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 18972640677
noncomputable def c1792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc0cf00fc00c03f000f0cfc
noncomputable def c1792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0e3cc8cf20f0403230c8ff2
noncomputable def c1792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1792tll c1792tlr
noncomputable def c1792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff3303cfcf33f3bfcefc38ccef33bc33
noncomputable def c1792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c1792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1792trl c1792trr
noncomputable def c1792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1792tl c1792tr
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1792t⟩
theorem c1792tll_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tll.values = true := by
  decide +kernel
theorem c1792tlr_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tlr.values = true := by
  decide +kernel
theorem c1792tl_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1792tll c1792tlr (by decide +kernel) c1792tll_closed c1792tlr_closed
theorem c1792trl_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792trl.values = true := by
  decide +kernel
theorem c1792trr_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792trr.values = true := by
  decide +kernel
theorem c1792tr_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1792trl c1792trr (by decide +kernel) c1792trl_closed c1792trr_closed
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1792tl c1792tr (by decide +kernel) c1792tl_closed c1792tr_closed
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 19004640677
noncomputable def c1793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c10f04c3203f0cfc00c03f000f03fc
noncomputable def c1793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0cc3f330fc3fef0f80fe33f8ffe
noncomputable def c1793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1793tl c1793tr
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1793t⟩
theorem c1793tl_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tl.values = true := by
  decide +kernel
theorem c1793tr_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793tr.values = true := by
  decide +kernel
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1793tl c1793tr (by decide +kernel) c1793tl_closed c1793tr_closed
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 19011088677
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf334c323cf3f3c00c003c0cf00c1
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 19011096677
noncomputable def c1795tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340c1003433c00c033000f0001
noncomputable def c1795tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c1795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1795tll c1795tlr
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffcfc0fff3ffc3fffccc3ffccccf23fcbc33f3ccf3f
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1795t⟩
theorem c1795tll_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tll.values = true := by
  decide +kernel
theorem c1795tlr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tlr.values = true := by
  decide +kernel
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1795tll c1795tlr (by decide +kernel) c1795tll_closed c1795tlr_closed
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 19011112677
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333fcbc333ccbfcd30c8cf20f34ccdf33433c00c003c0304fcd
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0fcff333cfcf3ffccf3f
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 19011192677
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcfff0cfcfd30c80c100c003c33f4c3f
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 19094240677
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c3233cbcf23cf3f3c00c003c0cf00c1
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 19126240677
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33fbc3330fc0c100c003c0ff0c32
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 20489504677
noncomputable def c1800t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc00d0c0c830ce00ff000c1000c003f0000f00fc1
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1800t⟩
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  decide +kernel
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 20489584677
noncomputable def c1801tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd30ff400c103f04c03d000f003fc000c003f003fc00ffc
noncomputable def c1801tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3fce003fc03ff0ffc830ce0c0c830f20cfc833ce
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1801t⟩
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  decide +kernel
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 20556640677
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03040fc1c0ff0c3fc00304003cc00f303f0000c003f030fc003fc
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fc30cecc338c0c3c00c8303233f043fc1cff04c00e
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200641) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200641) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 21004640677
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x226c03c9d180449e51b2e01135946cb889b000071e01120000e0936700003820112001ecb80001d6d201000928ad2d00000003201000128ada4000000001800008000123000000eb690000803ad2d0000456d201
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x89b56b593b226c03d64ec89b1eb593b0009594569c00200075a70008794569c89b000793b01127aca36936756b5aca011203ca36936700f5aca226d5ac9d193670007aca4d9c7ad6b28044d6b28da
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591395497798) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad6a7ad407ad6b23d6403cab289e51945603ac0038000), (unpackWindows 4 3 5 0x226c02240020000), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 2) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591395497798) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 21068640677
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x448007a2e4d1c0000e0889a000071e000105b48040000003201000075b480404480003820009082d2d00004e0b690000803ad2d000000eb69000000000600002000048c0001082da400024e0b4b4
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x44ce738530112784e14c044c2738532268001e0ec00242705a7000939c169c04480f08530008001d69c89a42739c2226939ce70889a00f09c2011309c28b8044ce70a2e2268784e7080021e105a7
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18419354158) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9ce709ccf09ce7084e078400784e0b841603ac0038000), (unpackWindows 4 3 5 0x226802240020000), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 2) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18419354158) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 21196640677
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003230ff000c103f07303c000c003f0000f003fc
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fc00ff0c3ff30ce3c0c8c00e0c338c0f3
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1806M : Machine 4 := unpackMachine4 21644640677
noncomputable def c1806tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x751c0000e093670000382000075b4804000456d20101120000e0800200eb4b4000938ad2d000000eb69000000000600002000048c000138ada400000003201
noncomputable def c1806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cea4e33746226d38cdd1acea00f3746226c03cdd1a8ea4e33746011279c6cb8044c671b2eb3a80001c7889b000071e0112001ecba8ea00f3746
noncomputable def c1806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2811592967966) c1806tll c1806tlr
noncomputable def c1806trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4480f38da011338ce36936700f38d2751d38ce3493674e338d2751d19c69393674671a4e4d9c001e939d471e71a4e4d9c79c6939d4700f38d2
noncomputable def c1806trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2cea46719bb226d19c66eecea1e719bb226c79c66ee8ea46719bbb3a8001e6ec89b00079bb000879c569c00246715a7a3a8001e6ee8ea1e719bb
noncomputable def c1806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536901031) c1806trl c1806trr
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011923774030) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9c6603ce3389e719c5603ac0038000), (unpackWindows 8 3 5 0x226d67528ea26ce751c02240020000), c1806t⟩
theorem c1806tll_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tll.values = true := by
  decide +kernel
theorem c1806tlr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tlr.values = true := by
  decide +kernel
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2811592967966) c1806tll c1806tlr (by decide +kernel) c1806tll_closed c1806tlr_closed
theorem c1806trl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trl.values = true := by
  decide +kernel
theorem c1806trr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806trr.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536901031) c1806trl c1806trr (by decide +kernel) c1806trl_closed c1806trr_closed
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011923774030) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 21708640677
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1347000038294a40001c780448000382000075b4804000456d201949c0000e0800200eb4b4000918ad2d000000eb69000000000600002000048c000118ada400000003201
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x226803c651a5291e3194694a403c651a92900f19464d2403c651a5290007946a4a4001e5180449e31a2e22680001c780448007a2e011318c68b93490007946
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828504401694) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa4a4001e2ec89a00078bb000878c569c00246315a794a4001e2ed3494631946226918c651a52946319464d2478c651889a1e31946a4a518c651800200075a7
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x11203c634c044c6318d3a4a518c632d34946318cb226918c632d3491e318cb226878c632e5291e318cba4a403c632d34900f18cba4a478c632e52946318cb
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553627482315) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828536060230) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x118c4f1880f18c5603ac0038000), (unpackWindows 7 3 5 0x44d1349525294a402240020000), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828504401694) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553627482315) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828536060230) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 20495856677
noncomputable def c1808t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0c338c03f00f34000d0033430320030403fc0000403f0000c030f0000f00fc1
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1808t⟩
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  decide +kernel
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 20495872677
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff00f3430320c33803fc0030403f0000c030f0000f00fc1
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 2) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 20495888677
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33040fc103ff00f3c00ff000c10ffc033f003fc030f0000c00f3000fc0003c
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffcc0ff300fc00ff30ffc30ce0cf3833f203f3430320ffc83fce
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 20495896677
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f003fc303203f0403cd0c33803fc03c0403f0000c030f0000f000c1
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 20495936677
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03dfc3040fc10030403fcfc004f0c1000f0f3f0fcfc030f0000c3c03000fc3c03c
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc0ff0c3383032cc0c8c03f3fff7f3fd0fff403fd0c3f7f0fd3cff7fffd
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 20495944677
noncomputable def c1813t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff00ff430320c33803fc0030403f0000c030f0000f00fc1
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1813t⟩
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  decide +kernel
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 20495952677
noncomputable def c1814t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0c3fc30ce00ff43032300fc03fc0030403f0000c030f0000f00fc1
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1814t⟩
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 2) c1814t.values = true := by
  decide +kernel
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 20495968677
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04003c00ff00ffc0cfc00ff0000c030f000fc03ff0
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc00ff303fcc3ff0cf383fce03ff430320c338c03f
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 20495976677
noncomputable def c1816t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc00ff00ff430320c33803fc0030403f0000c030f0000f00fc1
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1816t⟩
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  decide +kernel
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 21212640677
noncomputable def c1817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32f0c8f3200c80c10f04c3203f033c3cf003c00c03f030f03fc
noncomputable def c1817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fcfce03cccff3c38c0e0c3bff2f3c8ff20038cce
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  decide +kernel
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  decide +kernel
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 20518240677
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fc00ff033fc3cff0f03c000c003f0000f3f03c
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc3f800ff3c3fc30fe03f043032fc0c8f0fe
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 20521504677
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9272000e12649d8000a1d2272000e1240001daf201927203b5f000000003201227600028764b900ed4bc000803b52f08b900ed4bc4e60000123000000001804e640000600002000048c000003b5e4089c80ed7c0
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e60001da9d7248014cee0008001da9d7248007db692e4d7d96980448007db6011200533b800235f65a601120000e0b3048000382011276bed9649c8000951011676be5657259daf9595c9276bed948b935f65a6
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591765965137) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3b5e03b40038000), (unpackWindows 11 3 5 0x124e489cc97222e49cc1725808b5c9202240020000), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591765965137) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 20521512677
noncomputable def c1820tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f0fc00cf0f33c0fcf0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c1820tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fc033f3c33cf3cf000fcf00f00c3cf3fc0fff0000f3cc3c
noncomputable def c1820tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1820tlll c1820tllr
noncomputable def c1820tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c13f304f3013fc0400c1f3ff0f00100ff3c3fc03ff0fc01
noncomputable def c1820tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cdccf34ff0d3c334fccd3c034fc0d3cf040fc13ff04f30d
noncomputable def c1820tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1820tlrl c1820tlrr
noncomputable def c1820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c1820tll c1820tlr
noncomputable def c1820trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f32cfccb3c320cccb33320c0cb30320ff373fcd3ff343c32
noncomputable def c1820trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ecfcfb3c3e0ccfb333e0c0fb303ecf3cb33f2cffc83c3e
noncomputable def c1820trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1820trll c1820trlr
noncomputable def c1820trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fcf0ff3ffe0c0ff303f0cffb33fecc3f83cfecf3f83ffe
noncomputable def c1820trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fff3fffc0ff033ffccff0fcff3f3fcccfc0f3ff3cfc00ff
noncomputable def c1820trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c1820trrl c1820trrr
noncomputable def c1820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1820trl c1820trr
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c1820t⟩
theorem c1820tlll_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tlll.values = true := by
  decide +kernel
theorem c1820tllr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tllr.values = true := by
  decide +kernel
theorem c1820tll_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1820tlll c1820tllr (by decide +kernel) c1820tlll_closed c1820tllr_closed
theorem c1820tlrl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tlrl.values = true := by
  decide +kernel
theorem c1820tlrr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tlrr.values = true := by
  decide +kernel
theorem c1820tlr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1820tlrl c1820tlrr (by decide +kernel) c1820tlrl_closed c1820tlrr_closed
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c1820tll c1820tlr (by decide +kernel) c1820tll_closed c1820tlr_closed
theorem c1820trll_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trll.values = true := by
  decide +kernel
theorem c1820trlr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trlr.values = true := by
  decide +kernel
theorem c1820trl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1820trll c1820trlr (by decide +kernel) c1820trll_closed c1820trlr_closed
theorem c1820trrl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trrl.values = true := by
  decide +kernel
theorem c1820trrr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trrr.values = true := by
  decide +kernel
theorem c1820trr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c1820trrl c1820trrr (by decide +kernel) c1820trrl_closed c1820trrr_closed
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1820trl c1820trr (by decide +kernel) c1820trl_closed c1820trr_closed
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 20521584677
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf03d0c0c830fe00ff000c1000c003f0000f00fc1
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 20521592677
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0c3fcf03d0c0c830fe00ff000c1000c003f0000f00fc1
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 20524640677
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffc03043c103f03fc00c03f000f0ffc
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33ffcfe30fbc3e33f8ffe
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 20655840677
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000400c1c0ff330fc00ff3c3fcc00f3c3f0000f003f0000c30030c0fc030fc
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff00fffc00c30fecc3f8f03f0c0c8ffc1fff070fc1f03040fc1f3f04f03e
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 20783840677
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f070fc10030703fcf0ff300c1cc3f0003c0c3f303f0000c003f0f0fc003fc
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fff003c000fc0033c0fc30fecc3f830323ff07ffc13c0f80003
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249793) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249793) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 20911840677
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc10f04ffcf3f03fcfff3c3c03f003c00c03f030f0cfc
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc0fff00fc3f33ffcfe3ffbc3ef0c8c3e33fbffe
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 21103840677
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c323ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcc3ff0fc0ff3ffbffef0f8cfef3fbc03
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 21359840677
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c323ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fc0ff33fcffefff8cfe30fbc3ef3fbc33
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 21743840677
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c323ff3ffc0304cfcf3f003c00c03f003f03fc
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f03fccff3ffbffef0f8cfef3fbc33
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 21244640677
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ffc03043c103f0cfc00c03f000f03fc
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcffefff83f333fbcfe30fbc3e03f83fe
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 21766240677
noncomputable def c1831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcc0e03fcfc10f073c130cb0c1c3f00c1c0f0030c0c003c03f0cc1
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1831t⟩
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  decide +kernel
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 21769440677
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30cb3c13f04c0ec30700103040fc00c003cc3f03c1
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 21836640677
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fccc303fcc323f0703230383c103070c103f003000f303cc3f33c1
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 22028640677
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c103070c133040fc00c003cc0f30fc
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fcc0e3f0703230c8cc3
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 22284640677
noncomputable def c1835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf073fc03070c103f30fc00c003c0cf03fc
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc80f2c3c8cf20ccb33200cb03230c8f32
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1835tll c1835tlr
noncomputable def c1835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf380cec338cce0c3b30e003b00e3038f0e
noncomputable def c1835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0f0f3c3030f0c3330cfc3
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1835t⟩
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tll.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trl.values = true := by
  decide +kernel
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trr.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 22348640677
noncomputable def c1836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c1c3073fc0304cc1c3f333c03f303c00c003c0cf03fc
noncomputable def c1836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b00ecfc8cf20fc8ff203cb3323cc8c3200cb0320ccb0f2
noncomputable def c1836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1836tll c1836tlr
noncomputable def c1836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f303c00cfce000cc030f3b0ce3338f0e0c3b30e033b3ce
noncomputable def c1836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00ff3c33f0ccc3030f0c30f0f03f
noncomputable def c1836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1836trl c1836trr
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1836t⟩
theorem c1836tll_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tll.values = true := by
  decide +kernel
theorem c1836tlr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tlr.values = true := by
  decide +kernel
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1836tll c1836tlr (by decide +kernel) c1836tll_closed c1836tlr_closed
theorem c1836trl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836trl.values = true := by
  decide +kernel
theorem c1836trr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836trr.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1836trl c1836trr (by decide +kernel) c1836trl_closed c1836trr_closed
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 22924640677
noncomputable def c1837tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cff00c1c3070fc00c003c03f03fc
noncomputable def c1837tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b3f23fc8c323f04032c0c83f2
noncomputable def c1837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1837tll c1837tlr
noncomputable def c1837trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3ce3f38cce30380cec3383ce
noncomputable def c1837trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcff333cc3f3cfcc0ff
noncomputable def c1837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c1837trl c1837trr
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1837t⟩
theorem c1837tll_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tll.values = true := by
  decide +kernel
theorem c1837tlr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlr.values = true := by
  decide +kernel
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1837tll c1837tlr (by decide +kernel) c1837tll_closed c1837tlr_closed
theorem c1837trl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trl.values = true := by
  decide +kernel
theorem c1837trr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trr.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c1837trl c1837trr (by decide +kernel) c1837trl_closed c1837trr_closed
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 22988640677
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc038c320038032cf04fc1c0cb0c1cff00c1c3f003000f00fc0ff03c1
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcff30fcf3f303ff0f33f380f30f380cec338ccecf38cf3
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 1) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 21839840677
noncomputable def c1839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3038fc130cb0030f040c1c3040fc00c003cc3f33c1
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1839t⟩
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  decide +kernel
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 21903840677
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff30cb3c13f04c0ec30400103040fc00c003cc3f03c1
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 21967840677
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1c3043c1cf070fc00c003c03f00c1
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff030f0c303fc00330c800e303b003
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 1) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 22031840677
noncomputable def c1842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ff3038fc130c80030f040c1c3040fc00c003cc3f33c1
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1842t⟩
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 1) c1842t.values = true := by
  decide +kernel
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 22223840677
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0c01030703c00c303000f00fc
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff00303fcc320f073c13f04c0e
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 22287840677
noncomputable def c1844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c0ec00c0c100c003c03f03c1
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1844t⟩
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  decide +kernel
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 22351840677
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fcc0ec00cc0303043c100c003c03f0c32
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 22543840677
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f0c01030703c00c303000f00fc
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303fcc320f073c13f04c0e
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 22607840677
noncomputable def c1847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3038fc130cb0330f040c1c3040fc00c003cc3f33c1
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1847t⟩
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  decide +kernel
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 22671840677
noncomputable def c1848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070fc00c003c03f00c1
noncomputable def c1848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303ff033ff04c323038c33
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1848t⟩
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tl.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tr.values = true := by
  decide +kernel
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 22863840677
noncomputable def c1849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcc32cf04fc13038cc103070c103f003000f303cc3f03c1
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1849t⟩
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  decide +kernel
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 22927840677
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c103070c133070fc0ff303c00c003c03f33fc
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3338fce30c8cf2303b033
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 22991840677
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c103070c133070fc0ff303c00c003c03f33fc
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3f3b03330c8c0e3338cf3
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 21798312677
noncomputable def c1852tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2358806faac001875beab0006006faac6562001eab23588007aac656201beab1958800048c8d6200012323588000180000000006019588000180000800012300060007aac
noncomputable def c1852tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1875caab19589d72aac001801caab19588072aac8d6201caab0006496faac656325beab1958bd6faac8d6275beab00063d6faac8d62f5beab2358c96faac
noncomputable def c1852tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741774322348) c1852tlll c1852tllr
noncomputable def c1852tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e4b631032a000e5140002deb631000003ad8440000deb6310000392d8c5958c972aac8d6325caab2358bd72aac0018f5caab1958bd72aac001925caab00000003201
noncomputable def c1852tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1120000e0ab148000382ac6a392e5140caae4b945ac6ab92e5140caadeb945ac6ab7ae5140ca8deb945032a03ae516b1a80eb945ac6a37ae5140ca8e4b945
noncomputable def c1852tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962051053893) c1852tlrl c1852tlrr
noncomputable def c1852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428969101996) c1852tll c1852tlr
noncomputable def c1852trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcaae4b8beac6ab92e2f80ca8e4b8be032ab7ae2fab1aadeb8beac6a392e2fab1a80eb8be032a37ae2fab1a80038beac6a00022780ca80038be032a03ae2fab1a8deb8be
noncomputable def c1852trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac6ab92df2800200075a7032a392df2ab1a8e4b7ca032ab92df2ab1a8deb7ca032ab7adf2ab1a80eb7caac6a000df280ca80eb7ca032a37adf2ab1aadeb7ca
noncomputable def c1852trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54358194122) c1852trll c1852trlr
noncomputable def c1852trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1925bd75d958c96f5d70018f5bd75d958bd6f5d78d62f5bd75c0061d6f5d7656275bd75d958806f5d78d62001d69c006006f5d78d6201bd75e3589d6f5d7
noncomputable def c1852trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x656325c975e358c9725d76562f5c975e358bd725d7001925c975d9589d725d78d6275c975e35880725d7001801c975d95880725d7001875c975c0063d725d7
noncomputable def c1852trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2429015225815) c1852trrl c1852trrr
noncomputable def c1852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741743486375) c1852trl c1852trr
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 54358182046) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x92e4f5c8eb9007292def5bceb7806f5c96392d6f58deb01d6001c0018000), (unpackWindows 7 3 5 0x158d40cac6b1656200300020000), c1852t⟩
theorem c1852tlll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlll.values = true := by
  decide +kernel
theorem c1852tllr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tllr.values = true := by
  decide +kernel
theorem c1852tll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741774322348) c1852tlll c1852tllr (by decide +kernel) c1852tlll_closed c1852tllr_closed
theorem c1852tlrl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlrl.values = true := by
  decide +kernel
theorem c1852tlrr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlrr.values = true := by
  decide +kernel
theorem c1852tlr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962051053893) c1852tlrl c1852tlrr (by decide +kernel) c1852tlrl_closed c1852tlrr_closed
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428969101996) c1852tll c1852tlr (by decide +kernel) c1852tll_closed c1852tlr_closed
theorem c1852trll_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trll.values = true := by
  decide +kernel
theorem c1852trlr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trlr.values = true := by
  decide +kernel
theorem c1852trl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54358194122) c1852trll c1852trlr (by decide +kernel) c1852trll_closed c1852trlr_closed
theorem c1852trrl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trrl.values = true := by
  decide +kernel
theorem c1852trrr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trrr.values = true := by
  decide +kernel
theorem c1852trr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2429015225815) c1852trrl c1852trrr (by decide +kernel) c1852trrl_closed c1852trrr_closed
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741743486375) c1852trl c1852trr (by decide +kernel) c1852trl_closed c1852trr_closed
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 54358182046) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 21798384677
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf07cfc03040fc00c3c3000f0cfc
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcffefffbc3ef3f4c3230f83fe
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 21798392677
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f578073aac001875ceab00060073aac655e001eab1f578007aac655e01ceab1957800048c7d5e0001231f588000180000000006019588000180000800012300060007aac
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2afa8e6b9bd032ab9ae6f6afa80eb9bd0000b9ad8c40ca80eb9bd032a39ae6f40000003201000003ad845957cd73aac7d5e75ceab00064d73aac7d5f35ceab00000e6b631
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741505903276) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2afa8e6b7ce032ab9adf3aafa80eb7ceabea000df380ca80eb7ce032a39adf380ca800089eabea00022780448000382032a000e716afa80039c5abd20000e080ca80037ce
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x655f35cd75df57cd735d7655e75cd75df579d735d7001935cd75d95780735d77d5e01cd75df5780075a70008001d69d95780075a7001801cd75c0061d735d7
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953509779406) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953509779901) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d733ae601cd7358e6b01d6001c0018000), (unpackWindows 7 3 5 0x157d40cabeaf655e00300020000), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741505903276) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953509779406) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953509779901) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 21801440677
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3c01030703c00c303000f00fc
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30c8c3e03fcfc1f3043c1cf07fc1
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 21871840677
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1c3f00c1c30703c00c303000f00fc
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30fbc0303fffc10f073c13f04c32
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 21935840677
noncomputable def c1857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc0303fcc323f07fc130f83c103070c1c3f003000f00fcc0073c1
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1857t⟩
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  decide +kernel
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 21999840677
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c3f00c100c003c03f30c1
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff330fcc303fcc0330cb03e30fbc03
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 22063840677
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf070c10f070fc00c003c03f00c1
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc0303fc003ff04c3230fb003
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 22319840677
noncomputable def c1860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3ef00c0c100c003c03f03c1
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1860t⟩
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  decide +kernel
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 22575840677
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3307c0103070c1c0f00fc00c303000f30fc
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30fbc3303fffc10f073c13f04c32
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 22703840677
noncomputable def c1862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3ef0cc0c100c003c03f03c1
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  decide +kernel
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 22831840677
noncomputable def c1863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0ff30c8c3ef0fbcfc03040fc00c003c33f03c1
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1863t⟩
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  decide +kernel
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 22524640677
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80c10f04c3233f03fc00c003c03f0ffc
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3ffbffe0fcfcfef0f80fe33f83fe
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 23171056677
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303fc3cd30c83f2030400d00c003c00040cd
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 23171072677
noncomputable def c1866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0fc83c300fc3cd30c80c100c003c03340f2
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1866t⟩
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  decide +kernel
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 23171088677
noncomputable def c1867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff0fc8f3233c8ff20f340c1033403c00c03300cf0c32
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1867t⟩
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  decide +kernel
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 23427040677
noncomputable def c1868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcff233c83f20f0c0c130c803c00c03300cf0f32
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1868t⟩
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  decide +kernel
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 23494240677
noncomputable def c1869tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fc300f0c0fc00ff00ff0000c0c03000fc0003c
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c80fc10c0c830c133ff00f010030730c1
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1869tll c1869tlr
noncomputable def c1869trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33b300e0c3383ff20cfcb33f203fcb3ff2
noncomputable def c1869trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff03ffc0fc3ccf383fcecff3800ff
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1869t⟩
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tll.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tlr.values = true := by
  decide +kernel
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trl.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869trr.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 23503840677
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20cfc83032003040fc10c3c803fc03ff00ff0000c003f0000f00f01
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc0fc3300fc33ce0ffc830ce0ff3800ff
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 23532640677
noncomputable def c1871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c830103043c100f00fc00c00f00fc03fc
noncomputable def c1871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe0f0c0fff3f83fe30fbc3e33f8ffe
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1871t⟩
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tl.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871tr.values = true := by
  decide +kernel
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 1) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 23535840677
noncomputable def c1872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c80f01003040fc1000f003fc000c003f003fc00ffc
noncomputable def c1872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff003fcf0ff3cffc0fc30c3f833fe0fff8f03f
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1872t⟩
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  decide +kernel
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 23759840677
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc8f0ce00fc8f3f203fc800c10c0c833fc000c0003c0fff0f0f2
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3ffc3ffff0ffc33ff03ffc00fff03fc0ff303f38ffcef00fc03ff
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 23766240677
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc8cf2f0c80c130c8f3233f033c3cf003c00c033030f0ffc
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ffff383f333fff0ef33bff20fc8ff2f0383ce
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 1) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
noncomputable def c1875M : Machine 4 := unpackMachine4 23791840677
noncomputable def c1875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf0fe03fcff03f003043032000c0003c0cff003f2
noncomputable def c1875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1875t⟩
theorem c1875t_closed : every (GhostNGram.checkLocal c1875M c1875S 2) c1875t.values = true := by
  decide +kernel
noncomputable def c1875 : VerifiedNonhalting4 := ⟨c1875M,
  GhostNGram.check_neverHalts c1875M c1875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1875t_closed)⟩
noncomputable def c1876M : Machine 4 := unpackMachine4 23798240677
noncomputable def c1876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0fff0fbcfefff80c130c8cfc00c003c3ff03f2
noncomputable def c1876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1876t⟩
theorem c1876t_closed : every (GhostNGram.checkLocal c1876M c1876S 1) c1876t.values = true := by
  decide +kernel
noncomputable def c1876 : VerifiedNonhalting4 := ⟨c1876M,
  GhostNGram.check_neverHalts c1876M c1876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1876t_closed)⟩
noncomputable def c1877M : Machine 4 := unpackMachine4 23811056677
noncomputable def c1877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd0c0cb33cdf033433cd3cf3700c1c00340001000c0003c00304c0cd
noncomputable def c1877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fcfff30ffcf3ff3fffcf0ff333fcfc3f2c0fc8c3f203fcfcff3
noncomputable def c1877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1877tl c1877tr
noncomputable def c1877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1877t⟩
theorem c1877tl_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tl.values = true := by
  decide +kernel
theorem c1877tr_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877tr.values = true := by
  decide +kernel
theorem c1877t_closed : every (GhostNGram.checkLocal c1877M c1877S 2) c1877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1877tl c1877tr (by decide +kernel) c1877tl_closed c1877tr_closed
noncomputable def c1877 : VerifiedNonhalting4 := ⟨c1877M,
  GhostNGram.check_neverHalts c1877M c1877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1877t_closed)⟩
noncomputable def c1878M : Machine 4 := unpackMachine4 23811072677
noncomputable def c1878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0fcff20fcc0ff33c8fcd30c80c100c003c33343f2
noncomputable def c1878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1878t⟩
theorem c1878t_closed : every (GhostNGram.checkLocal c1878M c1878S 1) c1878t.values = true := by
  decide +kernel
noncomputable def c1878 : VerifiedNonhalting4 := ⟨c1878M,
  GhostNGram.check_neverHalts c1878M c1878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1878t_closed)⟩
noncomputable def c1879M : Machine 4 := unpackMachine4 23811096677
noncomputable def c1879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340c10c3433c00c033000f0001
noncomputable def c1879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc3f230c8f3233c8ff2
noncomputable def c1879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1879tl c1879tr
noncomputable def c1879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1879t⟩
theorem c1879tl_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tl.values = true := by
  decide +kernel
theorem c1879tr_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879tr.values = true := by
  decide +kernel
theorem c1879t_closed : every (GhostNGram.checkLocal c1879M c1879S 1) c1879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1879tl c1879tr (by decide +kernel) c1879tl_closed c1879tr_closed
noncomputable def c1879 : VerifiedNonhalting4 := ⟨c1879M,
  GhostNGram.check_neverHalts c1879M c1879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1879t_closed)⟩
noncomputable def c1880M : Machine 4 := unpackMachine4 24070240677
noncomputable def c1880tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff0c0fc00ff0003c000c0c03003fc0c03c
noncomputable def c1880tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc83032cc0cb30c133ff000c10c3040fc1
noncomputable def c1880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c1880tll c1880tlr
noncomputable def c1880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff03ffc0ff30ff3b3fce003fc33ce0c33b30cecffcb33f203fc83ff2cc03b33ce
noncomputable def c1880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1880tl c1880tr
noncomputable def c1880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1880t⟩
theorem c1880tll_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tll.values = true := by
  decide +kernel
theorem c1880tlr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tlr.values = true := by
  decide +kernel
theorem c1880tl_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c1880tll c1880tlr (by decide +kernel) c1880tll_closed c1880tlr_closed
theorem c1880tr_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880tr.values = true := by
  decide +kernel
theorem c1880t_closed : every (GhostNGram.checkLocal c1880M c1880S 2) c1880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1880tl c1880tr (by decide +kernel) c1880tl_closed c1880tr_closed
noncomputable def c1880 : VerifiedNonhalting4 := ⟨c1880M,
  GhostNGram.check_neverHalts c1880M c1880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1880t_closed)⟩
noncomputable def c1881M : Machine 4 := unpackMachine4 24079840677
noncomputable def c1881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc80ff20c0c830f200fc80ffc00304003c000c00ff000ff00fc1
noncomputable def c1881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff03fccc03f0c33833ce0ff3800ff
noncomputable def c1881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1881tl c1881tr
noncomputable def c1881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1881t⟩
theorem c1881tl_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tl.values = true := by
  decide +kernel
theorem c1881tr_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881tr.values = true := by
  decide +kernel
theorem c1881t_closed : every (GhostNGram.checkLocal c1881M c1881S 2) c1881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1881tl c1881tr (by decide +kernel) c1881tl_closed c1881tr_closed
noncomputable def c1881 : VerifiedNonhalting4 := ⟨c1881M,
  GhostNGram.check_neverHalts c1881M c1881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1881t_closed)⟩
noncomputable def c1882M : Machine 4 := unpackMachine4 24108640677
noncomputable def c1882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83c130cbc3203f03fc00c03f000f00c1
noncomputable def c1882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc3f303fccff0ff8ffef0f8cfef3fbffe
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1882t⟩
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tl.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882tr.values = true := by
  decide +kernel
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 1) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 24134240677
noncomputable def c1883tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc83032cc0cb30c10030430c103f040ffc00ff0c3fc300f00030300c0003c303f0cffc
noncomputable def c1883tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff03ffc0ff30ff3b3fce003fc33ce0c33b30cecffcb33f203fc83ff2cc03b33ce
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1883t⟩
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  decide +kernel
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 24143840677
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f203fc830320c3c803f203ff000c1000c0003c00ff00fc1
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff03fccc03f0c33833ce0ff3800ff
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 24172640677
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8c32f0c83f20ff00c100c003c03f03c1
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff0fcc0ff33fcffe33fbcfe0ffbffe
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 1) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 24175840677
noncomputable def c1886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc80fc10c0c80ffc000c0003c00ff000c1
noncomputable def c1886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffcf03f0cff83ffe03fcc00ff
noncomputable def c1886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1886tl c1886tr
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1886t⟩
theorem c1886tl_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tl.values = true := by
  decide +kernel
theorem c1886tr_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886tr.values = true := by
  decide +kernel
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 2) c1886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1886tl c1886tr (by decide +kernel) c1886tl_closed c1886tr_closed
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 24393440677
noncomputable def c1887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0cc0e0f0cfc3c30700103040fc00c003cc3f0c32
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1887t⟩
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 1) c1887t.values = true := by
  decide +kernel
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 24425440677
noncomputable def c1888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c3f3c01030703c00c303000f00fc
noncomputable def c1888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3f304c3230fb3c3
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1888t⟩
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tl.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888tr.values = true := by
  decide +kernel
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 1) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 24451048677
noncomputable def c1889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c3030403000f00cd
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1889t⟩
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 1) c1889t.values = true := by
  decide +kernel
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 24451056677
noncomputable def c1890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0334c320f0c0c100c003c000400d
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1890t⟩
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 1) c1890t.values = true := by
  decide +kernel
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 24451072677
noncomputable def c1891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff000c0c30f0c00d033400100c003c0304c32
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1891t⟩
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  decide +kernel
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 24451088677
noncomputable def c1892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3fc8f3233c83c30f340c1033403c00c03300cf0c32
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1892t⟩
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  decide +kernel
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 24451112677
noncomputable def c1893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3030f0c0cd00c003c0304c32
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1893t⟩
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  decide +kernel
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 24451136677
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c303f70fd30cb3c3
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 24451152677
noncomputable def c1895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c003c0304c32
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1895t⟩
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  decide +kernel
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 24707040677
noncomputable def c1896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33c8ff20f0c0c130c803c00c03300cf0f32
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1896t⟩
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  decide +kernel
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 24806240677
noncomputable def c1897tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x337cae6bbcc001803ad35189c80ebbcccdf203aef3189cae6bbcccdf2000227000200ebab800000000600002000048c627200022700022e6bab8
noncomputable def c1897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x139b8007caebe6e001f2b93988000382be620000e080c48007cae000075d58440004d756110000000c8040001d6e201000135b88040448000382
noncomputable def c1897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1659286740) c1897tll c1897tlr
noncomputable def c1897trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e6b7336272001d71c00200075a7001875cd69c0064d735a74e6f35cf2baf9bcd73cae4e6e75cf2baf9b9d73cae031335cf2b800000eb713
noncomputable def c1897trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6eb9ae79ef9b80eb9e70312b9ae79d39bae6b9e7cdf335cd77c0c480eb9e7627275cd77f37c9d735df627335cd77d39b80eb9e7
noncomputable def c1897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538113557959) c1897trl c1897trr
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52778450094) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b99d735cd603ac0038000), (unpackWindows 8 3 5 0xcdf2c4e6f9ba737001806240020000), c1897t⟩
theorem c1897tll_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tll.values = true := by
  decide +kernel
theorem c1897tlr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tlr.values = true := by
  decide +kernel
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1659286740) c1897tll c1897tlr (by decide +kernel) c1897tll_closed c1897tlr_closed
theorem c1897trl_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trl.values = true := by
  decide +kernel
theorem c1897trr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897trr.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538113557959) c1897trl c1897trr (by decide +kernel) c1897trl_closed c1897trr_closed
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 2) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52778450094) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 24812640677
noncomputable def c1898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8c3e03043c130c80fc0ff03f000c00f000f0301
noncomputable def c1898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff83c333fbcfe3ff80ff
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1898t⟩
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tl.values = true := by
  decide +kernel
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898tr.values = true := by
  decide +kernel
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 1) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 24815840677
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f833fe003040fc10c0c803fc03ff00ff0000c003f0000f00f01
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffcffff0cffcf3ff03ffc30ff3c3fcf03f00f0c0fc3003fc03ff
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 2) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 25033440677
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfcfc0e0fccff3c3070010304cfc00c003cf3f0c32
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 25065440677
noncomputable def c1901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1f3f3c01030703c00c303000f0cfc
noncomputable def c1901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f3f304c32f0fb3f3
noncomputable def c1901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1901tl c1901tr
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1901t⟩
theorem c1901tl_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tl.values = true := by
  decide +kernel
theorem c1901tr_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901tr.values = true := by
  decide +kernel
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1901tl c1901tr (by decide +kernel) c1901tl_closed c1901tr_closed
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 25091048677
noncomputable def c1902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3fcc3f3cfcfff3f3370c1333703c00c003c0304c32
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1902t⟩
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 1) c1902t.values = true := by
  decide +kernel
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 25091056677
noncomputable def c1903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfccc320fccff333370c1c03400100c003c0307ccd
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1903t⟩
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  decide +kernel
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 25091072677
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d33370c13307cc1c0f0c0100c303000f00c1
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcff3ffcf03ff3cc3f330cb03333cf3f3
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 25091096677
noncomputable def c1905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fccf230c8f323fc8ccd030430d0cf00300cc003c0004fcd
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1905t⟩
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  decide +kernel
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 25091136677
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c1330703c00c303000f3c01
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3fcfff303fc3f333f7cfd30cb3f3
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 25091152677
noncomputable def c1907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fccffd30c80c100c003c33f7c3f
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1907t⟩
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  decide +kernel
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def c1908M : Machine 4 := unpackMachine4 25190240677
noncomputable def c1908tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3201cdf203b6f3009cb66dbcccdf2d9b6f3337c800089c00000000600002000058c03f2000227009c80edbcc
noncomputable def c1908tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f9bcdb3cb64e6e76cf2daf9b9db3cb64e6f36cf2d939b8007cb67e620000e0af988000382001e001f2daf9b8007cb6
noncomputable def c1908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265090) c1908tll c1908tlr
noncomputable def c1908trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9c9db36df000076ceafc0fc80076c7cdf2001db1c0004db3aa7001336cf3580003675483000003b5e4c00200076af
noncomputable def c1908trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6ed9b679c004b66d9e74e6ed9b679d39b80ed9e7027336cdb7f37ccdb36df001e03b679ef9b80ed9e7
noncomputable def c1908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3538144671455) c1908trl c1908trr
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1239104726) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d99db36cda03b40038000), (unpackWindows 9 3 5 0x66f903f204e6f9ba737001e00240020000), c1908t⟩
theorem c1908tll_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tll.values = true := by
  decide +kernel
theorem c1908tlr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tlr.values = true := by
  decide +kernel
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265090) c1908tll c1908tlr (by decide +kernel) c1908tll_closed c1908tlr_closed
theorem c1908trl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trl.values = true := by
  decide +kernel
theorem c1908trr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908trr.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3538144671455) c1908trl c1908trr (by decide +kernel) c1908trl_closed c1908trr_closed
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1239104726) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 25350240677
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3040fc1003040ffc33ff030c100ff0c03c303f00ff0000c0c030000f0c3fc
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff303fc33f3cff3803f3ccfcc33ceccf3830cecc0cb300ecc3383fce
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 25359840677
noncomputable def c1910tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf380fc10c0c830ce00ff00ffc000c00ff0000f000c1
noncomputable def c1910tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff003fcc0ff30ffc3ff30c3cc03f30cfccc03f
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1910t⟩
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  decide +kernel
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 25388640677
noncomputable def c1911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f83c130cbc3203f03fc00c03f000f00c1
noncomputable def c1911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fff3f8ffefff8cff
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1911t⟩
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tl.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911tr.values = true := by
  decide +kernel
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 1) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 25391840677
noncomputable def c1912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230f83fc03043c103f0cfc00c03f000f3cfc
noncomputable def c1912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fcfc3f33f8ffef0cc0ff
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1912t⟩
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tl.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912tr.values = true := by
  decide +kernel
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 1) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 25446240677
noncomputable def c1913tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6eb8aeb1093b80ebac4bd6e03aeb1093bae2bac4bd6e0001e7000200eb9b400000000600002000048c24ee0001e700022e2b9b4
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9dea75c6eba77a8007baeadea001eeb80499d71bae9dde0000e0ab778000382000075b4804000456d20101120000e080498007bae
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1913tll c1913tlr
noncomputable def c1913trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x915c573c93b80075bfbd6e001d6fc0021d715cf000003ada4c0002e2b693012715c6eba77ac571baeadeb15c6eb800200075a7
noncomputable def c1913trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7aae2b8dfadea03ae37c049ae2b8df9deab8ae37c04980eb8dfbd6e75c575c93bc5715d7bd6f15c575e77a80eb8df
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634478073303) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987851717550) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22b89d715c5603ac0038000), (unpackWindows 7 3 5 0x17adc93bd6f59dea024c0020000), c1913t⟩
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tll.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlr.values = true := by
  decide +kernel
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trl.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trr.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634478073303) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987851717550) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 25452640677
noncomputable def c1914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8c32f0c8c3e0ff00c100c003c03f03c1
noncomputable def c1914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fff3f8ffefff8cff
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1914t⟩
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tl.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914tr.values = true := by
  decide +kernel
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 1) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
noncomputable def c1915M : Machine 4 := unpackMachine4 25455840677
noncomputable def c1915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe00fcc30320c3f833fe03ff000c1000c0003c00ff00fc1
noncomputable def c1915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf3ff03ffc3fff3c3fc03ff3c0fc00ff0c3fc33ff
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1915t⟩
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  decide +kernel
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part093
