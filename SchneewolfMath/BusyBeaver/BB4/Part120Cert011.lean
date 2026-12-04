import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c1084M : Machine 4 := unpackMachine4 25068913477
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbcfd00fbc3e3ff00c100c3c3033f0cfd
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30cfc330fcccff
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 748929237
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330304cfd00f80cc00c3c3000303cc
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 3308929257
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f400fd00f3000c103f0433f003fc030f0000c0f03000fc03ff0
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf03ff830330c33ccffd000f8c3fd0c3f403fd03ff403fe
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 4588929257
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc1003f400c103f043fc130fc003cc000c0f03000fc0c3cc
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3033cc0cc30cf300f803fe0c3f730fd000f8c3fe
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 5868929257
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf30ff00f303f000c0c30f0c33f0
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4fc1c3043c1cf040fd
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc3fe00f80fec3fb3fe
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 8428929257
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c33c003e003f430fd00ff803cc0030403f0000c0f03000c300fc1
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 9708929257
noncomputable def c1090tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc00ff0033c0fcf000fc0ff30003c0fc30000c0f0303ccc0f0f0
noncomputable def c1090tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd0c3f40c3d00cf40f3d00f040fc100f300fcc00304003d
noncomputable def c1090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1090tll c1090tlr
noncomputable def c1090trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fe03ff80c3e003f80cfe03ff43ffd0f3f403fd0cff4003e
noncomputable def c1090trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c3f0f0c33c3ccf0c03c3c0f0f0cc33330fccc330f
noncomputable def c1090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1090trl c1090trr
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1090t⟩
theorem c1090tll_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tll.values = true := by
  decide +kernel
theorem c1090tlr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tlr.values = true := by
  decide +kernel
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1090tll c1090tlr (by decide +kernel) c1090tll_closed c1090tlr_closed
theorem c1090trl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090trl.values = true := by
  decide +kernel
theorem c1090trr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090trr.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1090trl c1090trr (by decide +kernel) c1090trl_closed c1090trr_closed
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 12268929257
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f400c103f0403f0000c0f0300ccc003cc
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c030f0c33c3033033f4003e00ff80c33
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 16108929257
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f4c03d3c0f400c10cf303fcc03f0430cc03fc03ff000fc000303c0c030f00cfc003cc
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c3fc33ff03ff8003e00ff8303333ff4f3fd03ff403fd0c3f4f0fd30ff4fffd
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 17388929257
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2006f5c8626201bd7200063d779246262f5de492298bd77924000801d649189880759240000000060089380001808a4e00006022988075924
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13148debbc50312b7aef153148003a9d0000b7ad8c40c48debbc50000000c8040000deb6110018f5bd721898bd6f5c88a62f5bd7200448003a9d
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399072200) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6006f4ae626201bd2b8002000048e6262000123a298800048e4c6437adf740c92deb7dd0124000df5531900037d5032437adf753192deb7dd
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc4adeb8bf4c52b7ae2fd31480038bf031237ae2fd3148deb8bf01120000e0d31480003830018f5bd2b9898bd6f4ae8a62f5bd2b80c480038bf
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377399071918) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311221136325) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1eb7806f5bd637ac0018000), (unpackWindows 8 3 5 0x8a62c4c40062629031202240020000), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399072200) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377399071918) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311221136325) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 18668929257
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f40c10f070fd3f33ff00f303f000c3c303fc3fcc
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcff30cc0fe0ffbffdcff4ffd00fbc33
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 21228929257
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d0f300c10f043f000c3c3003c00cc
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30ccc3f33fc0fe33f43fd00f83fe
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 22508929257
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe30cccfd0f040fd0f30030f0c03f003043fd
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 23788929257
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe30cccfd0f040fd0f30030f0c03f003043fd
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 25068929257
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f43c13f300c1c0f4ff03330cf000c3c300fc03cc
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fc3fe30cc03e0ff73fd03f83f3
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 2028929277
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0fc0f8cfd00f80fec3073cc0307c3000c30300f30cc1
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 5868929277
noncomputable def c1100tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf30ff00f303f000c0c30f0c33f0
noncomputable def c1100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4fc1c3043c1cf040fd
noncomputable def c1100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1100tll c1100tlr
noncomputable def c1100trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc3fe00f80fec3fb3fe
noncomputable def c1100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c1100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1100trl c1100trr
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1100t⟩
theorem c1100tll_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tll.values = true := by
  decide +kernel
theorem c1100tlr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tlr.values = true := by
  decide +kernel
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1100tll c1100tlr (by decide +kernel) c1100tll_closed c1100tlr_closed
theorem c1100trl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trl.values = true := by
  decide +kernel
theorem c1100trr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100trr.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1100trl c1100trr (by decide +kernel) c1100trl_closed c1100trr_closed
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 9708929277
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f33f403e03f80c10f040f000c3c300f3003d
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 10988929277
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f80fe30cc0c100c3c300f30cfd
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 12268929277
noncomputable def c1103tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf00ccc0f3303c3c03c30000c030303c0c0fc30
noncomputable def c1103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f430fd033f40fc100f300fcc0030400fd
noncomputable def c1103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c1103tll c1103tlr
noncomputable def c1103trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33000cc3033030cc0cfe000f80c3e003f803fe
noncomputable def c1103trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c330f0c33c3c0f0003c300f0303c030f
noncomputable def c1103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c1103trl c1103trr
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c1103t⟩
theorem c1103tll_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tll.values = true := by
  decide +kernel
theorem c1103tlr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tlr.values = true := by
  decide +kernel
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c1103tll c1103tlr (by decide +kernel) c1103tll_closed c1103tlr_closed
theorem c1103trl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103trl.values = true := by
  decide +kernel
theorem c1103trr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103trr.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c1103trl c1103trr (by decide +kernel) c1103trl_closed c1103trr_closed
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 14828929277
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c300f30cfd
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 18668929277
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc33f0cc0fef3f403ec3fb0c1ff300c1cf30030f0c03cc3f30cfd
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 21228929277
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03e03f8c330f300c100c3c300330cfd
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 22508929277
noncomputable def c1107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe30cccfd0f040fd0f30030f0c03f003043fd
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1107t⟩
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  decide +kernel
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 23788929277
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fe30cc0c100c3c300f30cfd
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 25068929277
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdff300c1c3043cccf30ccc00c3c30f330fcc
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcff3ffccc3f30cc3f3c0f80fec3fb3f3
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 4588929297
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03e30cc0c100c3c300f30cfd
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 17388929297
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffc3303fcc3ef3f403e30cf0c1ff300c1cf30030f0c03cc3f30cfd
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 748929337
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0cfc3000c3033c0cfcc3cf000c3c300cc3ff0
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf3333f4ffd0f33fcc030403e
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 749089357
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c330308cfd00083c20c043cc000400c00c3c3003300c1
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 749889357
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc0c07cccfc300cc0f33cf0ffc033000c3c30fcc3c0c
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc0c20f08cfd30f4f3d3ff403e
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 750049357
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0c20f0803e0c040c100c3c300f30cfd
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 750209357
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30103043cc0333cccff33ff0f033f3000c3c30f3c3f0c
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc3300f833e3ccc3020308ffd3cf4cfd00083c2
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 750849357
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cc0f233f4ffd0fc830103040cc00c3c300f30c3d
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 751809357
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0f20fc803e0c040c100c3c300f30cfd
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 749569377
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0c080c13f33fcc33f4cccf330c0c00c3c30f0303cc
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf303cccf30fcff3e30cc33e30fbc3e3cfbc33
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 749889377
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfdff303cc3f300c1fc33ff0f033f3000c3c30f3c3ccc
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3fcf833e3cf8c3e0c0803ef0f8c33
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 750049377
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f40013f33fcc0307cccf033f0cf3c0030f0c3f30ffc03cc
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff33f0ccf3333cff3e0cf8f3e30f80020c0803ef0f8c33
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 750209377
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff40c13f33fcc33f7cccf033f0cf3c0030f0c3f30ffc03cc
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3fcf833e3cf8c3e0c0803ef0f8c33
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 751169377
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ccbfcc0304cfdf3303cc00c3c30f030fcc
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfc3333cfcf33cfbf3e30fbc3e0cf8c33
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 751649377
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f7cfdff303cc3f300c1fc33ff0f033f3000c3c30f3c3ccc
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3fcf833e3cf8c3e0cc803ef0f8c33
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 751809377
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff40c13f33fcc33f7cccf033f0cf3c0030f0c3f30ffc03cc
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff33f0ccf3333cff3e0cf8f3e30f80f20fc803ef0f8c33
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 751969377
noncomputable def c1126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0cf033cf000c3c30fcc3ff0
noncomputable def c1126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7fccf3303cc3f300c1
noncomputable def c1126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1126tll c1126tlr
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcc0f33ccff3333ccc333cfbf3ef0f833200f8c3e0cfbc33
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1126t⟩
theorem c1126tll_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tll.values = true := by
  decide +kernel
theorem c1126tlr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tlr.values = true := by
  decide +kernel
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1126tll c1126tlr (by decide +kernel) c1126tll_closed c1126tlr_closed
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 3308929397
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f430fd003040fc1300f40ff00ffc030f0000c0f0300cfc003cc
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c303303ccc30cf000f803fe30ff40ffd33ff40ffe
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 4588929397
noncomputable def c1128tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1c974d73824001a01cd701c970073824000935ce0908974d73824000135cc6000020073824000000006008938000180724e00006008970073824
noncomputable def c1128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e6b9b5011239ae754044800399d4b92000e6740000e6b9b5726b35cd7000000003201726a01cd700006cd735c0226b35cd7000002e63201
noncomputable def c1128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591229564352) c1128tll c1128tlr
noncomputable def c1128trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4480003834b920000e0dc9700734ae225d35cd2b9c974d734ae725c00012380024d7348e0112b9ae7552e4ae6b9d50008000123889700734ae
noncomputable def c1128trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b92b9add3c0448e6b74f4b9239add3c044ae6b74f0112b9c2aed2e4ae70abb0000b9c1a4c0448e70abb4b9239c2aed2e4800374f
noncomputable def c1128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15140499) c1128trl c1128trr
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298303203797) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b980735cd639ac0018000), (unpackWindows 6 3 5 0x1c97112e4b9202240020000), c1128t⟩
theorem c1128tll_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tll.values = true := by
  decide +kernel
theorem c1128tlr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tlr.values = true := by
  decide +kernel
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591229564352) c1128tll c1128tlr (by decide +kernel) c1128tll_closed c1128tlr_closed
theorem c1128trl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trl.values = true := by
  decide +kernel
theorem c1128trr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128trr.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15140499) c1128trl c1128trr (by decide +kernel) c1128trl_closed c1128trr_closed
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298303203797) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 9708929397
noncomputable def c1129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3cf00fc00f000c3c30fcc0cf0
noncomputable def c1129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40c10f043ccf033f0cf333fcc
noncomputable def c1129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1129tll c1129tlr
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cff33ccccf3303cc3303f83fe00f8cfd0ff4ffd0cf8333
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tll_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tll.values = true := by
  decide +kernel
theorem c1129tlr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tlr.values = true := by
  decide +kernel
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1129tll c1129tlr (by decide +kernel) c1129tll_closed c1129tlr_closed
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 10988929397
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1ff300c1f333c0cfc303cc3fc3cf00fc3f3000c3c3033c3ff0
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf3fccf3333ccc0f30cc0fe0ff803e0ff4ffd0cf8333
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 16108929397
noncomputable def c1131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9b6ef990998807b6d8766201edb632e9b769e54cba63da7950045b769e54002201edb632e98009e54265c01eed31d97007bb4c0001b6ec600000000018022ce0000601d338000180000801eecb00458f69e54
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcbb23db77140000f6ddc501323db77148baedbb4b522ea01ed2d5d3a807b4b574ebb6ed2d40458003d9d0000dd8c805d3a800048d7663b6edbc1d976dbbe640023b6edbc0998edbb6f00000000c8072e98003d9d
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 659124108900) c1131tll c1131tlr
noncomputable def c1131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xcba60000e0dd976dbb9a601160000e0dd97007b9a6765c0002698997007b9a6265db6ee698002000058e0132dda5dc72ecb76977101323da5dc404cb76ddc5cbb2ddb77172ec8009771cbb23da5dc40026dbb58e
noncomputable def c1131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32e9b76daefcba63db6bbc045b76daefcba6000ebbc9976d3cccf765db4f333c0458f6daef265c04f333c04cb77c8bbcbb2ddf22ec04c8f768bb0000ddf224c0026d3ccafcbb23dda2edd97013cccf
noncomputable def c1131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16214163) c1131trl c1131trr
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58121669) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6dbb00f6ddb47b6b7691ed200240018000), (unpackWindows 8 3 5 0xcbb202672e9bb2e265c022c0020000), c1131t⟩
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tll.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlr.values = true := by
  decide +kernel
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 659124108900) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131trl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trl.values = true := by
  decide +kernel
theorem c1131trr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trr.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16214163) c1131trl c1131trr (by decide +kernel) c1131trl_closed c1131trr_closed
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58121669) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 23788929397
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0f300c10f043f000c3c3033c0ff0
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fcc3300f80fe0ff8333
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 748929437
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cccfdfff00c1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 748929457
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3333f403e0ff0030f0c00c1
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 2028929477
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13ff3ffc03043fc00c3030f0c33fc
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfe30cc03ef304cfdf3f703e
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 5868929477
noncomputable def c1136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00c10ff33fc3ff33f03fc3c3000c0c300fc3ff0
noncomputable def c1136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdff040fd0f073c13f070fd
noncomputable def c1136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1136tll c1136tlr
noncomputable def c1136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ccc333ffbffe00cfcfe0ffb0fe00f80fe33fb3fe
noncomputable def c1136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03cc0ff03cccf
noncomputable def c1136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1136trl c1136trr
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1136t⟩
theorem c1136tll_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tll.values = true := by
  decide +kernel
theorem c1136tlr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tlr.values = true := by
  decide +kernel
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1136tll c1136tlr (by decide +kernel) c1136tll_closed c1136tlr_closed
theorem c1136trl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136trl.values = true := by
  decide +kernel
theorem c1136trr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136trr.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1136trl c1136trr (by decide +kernel) c1136trl_closed c1136trr_closed
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 9708929477
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffcfff00c133f3cfc00c3c3003f03fc
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfe30cfc3330fbc3e33f7cfd00f8cfe
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 10988929477
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc33f0cccfe30fbc3ef3fbcfd0304cfd3ff0030f0c03fcfff003e
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 12268929477
noncomputable def c1139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f3303c3c0fcf00f0c0fc30000c030303c0c03330
noncomputable def c1139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f83cfd0cff4003e003f430fd03ff000c103f040cfd
noncomputable def c1139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1139tll c1139tlr
noncomputable def c1139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c3c330cccc000f000cc30330f3f803fe0cff80c33
noncomputable def c1139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f33c30cf3c33c3ccf00c3c330f0303c3c0f3f03cf30f
noncomputable def c1139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c1139trl c1139trr
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c1139t⟩
theorem c1139tll_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tll.values = true := by
  decide +kernel
theorem c1139tlr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tlr.values = true := by
  decide +kernel
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1139tll c1139tlr (by decide +kernel) c1139tll_closed c1139tlr_closed
theorem c1139trl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trl.values = true := by
  decide +kernel
theorem c1139trr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139trr.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c1139trl c1139trr (by decide +kernel) c1139trl_closed c1139trr_closed
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 14828929477
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0fccfef3f403ef3fbffc03043fc00c3c303ff0cfd
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 18668929477
noncomputable def c1141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3ff3f803e33f8c3333f7ffc03043fc00c3c303ff3cfd
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1141t⟩
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  decide +kernel
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 21228929477
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff3cfc00c3c3033f03fc
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc33f0cccfef3f403ef0fbcfe
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 22508929477
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00f8cfe30cc0c100c3c300ff0cfd
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 23788929477
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00f8cfe30cc0c100c3c300ff0cfd
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 25068929477
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f8cfe33f7cfd00f8ffcfff0cfc00c3c300ff00c1
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f33ffbffe30cfc3f
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 3308929497
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d303f403fc003040fc10cfc00ff0000c0f0300c3c03ff0
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ffe0c0cc30cf33ff4003e00ff4c3fd03ff403fe
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 4588929497
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33333ccfd00fb03ecff00c100c3c300ff30c1
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 17388929497
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30cc03ef0fbc3333f7ffc03043fc00c3c303ff3cfd
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 3308929537
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d303f403fc003040fc10cfc00ff0000c0f0300c3c03ff0
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ffe0c0cc30cf33ff4003e00ff4c3fd03ff403fe
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 16108929537
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc13c0f40ffc0fff000c10c3f003fc000c0f03003fc033fc
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe3c3f4f3fd3fff40ffe
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 3308929557
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d303f403fc003040fc10cfc00ff0000c0f0300c3c03ff0
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c0ffe0c0cc30cf33ff4003e00ff4c3fd03ff403fe
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 4588929557
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd03f043fc1cff04c3fc000c0f03000ff000c1
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33f30330c33cc3fe000f8c03e00ff83033
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 16108929557
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03d0c3f43ffc003040fc10c3f003fc000c0f03003fc033fc
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc0ffe0c0cc30ff3fff4003e00ff4f3fd03ff403fe
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 17388929557
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1958d62b00064e358ac62df38d62b1eb7ce358ac000801ce2918b780738a40000000060089380001807a4e0000601eb780738a4
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xc5c6b1abd00011ac58c40c58e71abd5bd639c6af4044800399d7adf58d62b00000003201000039c58456f4800399d
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698615744684) c1154tll c1154tlr
noncomputable def c1154trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1958d57180064e355c662df38d5719eb7ce355c6001801cd7198b780735c6000800012398b7800048e7ade0001239eb780735c6
noncomputable def c1154trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16f5c6b17d7031639c5f5d6f58e717d703171ac5f5c0c580037cf7adf58d571804480003835bd20000e0d6f580037cf
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1698615743942) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577803520701) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d671a80738d6239c40018000), (unpackWindows 9 3 5 0x3d6f62de00316f5818b5bd202240020000), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698615744684) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trl.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154trr.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1698615743942) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 2) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577803520701) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 749089577
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333f43c200f83fc00c3c3003f00c1
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 750049577
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0c20f0803e0c040c100c3c300ff0cfd
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 750209577
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f403fc03ff000c13fcc0f3f0000c0f0303f0c0fff0
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc0c3e0c0cc3c3303c080fc20fff4000203008003e
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 750849577
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333ff43f200f80c100c3c300ff0cfd
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 751809577
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3f200f80c100c3c300ff0cfd
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 3308929597
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03d303f400c10cff03ffc03f040ff00ffc030f0000c0f0300cfc003fc
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c30cf0c0cc0ff30cf3c003e00ff80ffd00ff4c3fd33ff40ffe
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 4588929597
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e300f800c10c3f730fd30ff033fc000c0f03000ff0f3fc
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfcff3c30cfcc33c0fcf03fcc3ff330ff83033cc0cf3ff3
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 16108929597
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3ff3ff403e30ccffc0304cfc00c3c300ff0cfd
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 17388929597
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f4003e0030430fd3c3f433fc3cff3f030000c0f03000ff3f3fc
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffc3fc0fff0fffff03303fcff3fe0cff8f3fe0c0ccf0ff
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 3308937217
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f43fc1cff04c03d0c30730c1000c0f030003040fc1
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3033cc0cc30cf300f803fe00ff4c3fd000f8c3fe
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 4588937217
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fdcff0430fdcc3f40fc1000c0f030003043fc1
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33f30330c33cc3fe000f8c03e00ff83033
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 5868937217
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfecff403e33f40fdc3f43fdcf070c10f07c3000c0c300304fc1
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfc03cc33003c0330ffb3fec0ccc0f
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 8428937257
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c33c03fd000f803fe003040fc1000c0f03000c3030fd
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 8428937457
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc10c3f730c103f043fc130cf000c1000c0f03000cf030c1
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3033cc0cc30cf300f803fe00ff4c3fd000f8c3fe
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 9708937297
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f304f0c103304f00c000c330303c0c000c1
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f7c0fd0c3f4033d03f04ffc1f00f7c33d
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1169tll c1169tlr
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33f300f0c33c30f30c0cf3033cc3cfc3fef03f803fe00cfbc3fd000fbc03ef0cfbc033
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0xfcc3f00), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 9708937397
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4cfd0f07fcc030403dfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f33ccff33c3c3fe30cc33e3ff403e03f8f33
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 9708937597
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4cfd0f07ffc030403dfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc0f33ccff33c3c3fe30cc33e3ff403e03f8f33
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 10988937297
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff4003ecc3f7c0fd0c3f403fd03f0400c13cf04f030000c330303c030ffc1
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33f30f3cc0cc30f3cc03fc3fef00cfc0fe00cfbc33e00ff83033
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 10988937397
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff40c1f333fcc0f07ff0f033f3000c3c30f3c3f0c
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3fccc0f3c3cc333ccc0fe00f833e0ff8cf3
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 10988937597
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c133f7cfc00c3c30f0f3ffc
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccc0f333cc330cf80fe0ff8cf3
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 12268937217
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c0f3f00fcc0ff303c3c0fc300ccc0f030000c030300f0c0f330
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd0fff43cfd00ff433fd003f430fd0030403c103f040cfd
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc3033030cc3c3300ff80ffe030f800fe033f80033
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c3f0f0c33c3ccf00c3c330f0c03c0c0f0f03c0f0f
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 16108937217
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc03fd000f803fe03f04f03d000c0f0300030430fd
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 17388937217
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b5e01ce295af4800399d000801ce2954d780738a50000000c8040000e715110000000060089380001807a4e0000600044800399d
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa6c6b1abd7b5f58d62d40a68e71abd6bda39c6af400556358b5001538d62d54d7ce358b57b5f38d62d54d7d6358b5
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74126633) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1558d5b180054e356c6535f38d5b19ed7ce356c6001401cdb194d780736c6000800012394d7800048e7b5e0001239ed780736c6
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1af6c6b17d7029a39c5f5daf68e717d7029b1ac5f5c0a680037cf7b5f58d5b1804480003836bd20000e0daf680037cf
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432327771846) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852949863101) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d671a80738d6239c40018000), (unpackWindows 9 3 5 0x3daf535ed7b40a6800a6bd202240020000), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74126633) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432327771846) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852949863101) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 18668937217
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0ff8c33f0cfc3f
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 21228937257
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c100f43cc00c3c3003300c1
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fe0ff403e03f8c33
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 21228937277
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0ff803e03f8c3333f40c10f040cc00c3c300f303fd
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 21228937457
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0f04c3d03f43fc00c3c3003f00c1
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fe3ff403e03f8c33
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 21228937477
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf8ffdfff7cfd0f04cfd0ff7ffc0ff0ffc33f0030f0c00fcf3f00c1
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0ffc3330fccfffff83fe3ff8cfef0f80fef3f8c33
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 22508937217
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cc0fe0ff8c3f0ff40fd33f40c100c3c300f0403e
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 23788937217
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcc3303f83fe30fccfd0ff40c100c3c300f0403e
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 25068937257
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1f330fcc00c3c303333fcc
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff703dcf04fc1ff070fd
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe30cc0fefff403ec0fb0fe
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff3fcfff330ff0ff
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 25068937277
noncomputable def c1186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1ff300c1c307ccc00c3c303330fcc
noncomputable def c1186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd3f07fc133f43fd
noncomputable def c1186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1186tll c1186tlr
noncomputable def c1186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc330fcc3fec0f80fec3fb3fe
noncomputable def c1186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3ffcfff0ffffccc3f03fccff
noncomputable def c1186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1186trl c1186trr
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1186t⟩
theorem c1186tll_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tll.values = true := by
  decide +kernel
theorem c1186tlr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tlr.values = true := by
  decide +kernel
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1186tll c1186tlr (by decide +kernel) c1186tll_closed c1186tlr_closed
theorem c1186trl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trl.values = true := by
  decide +kernel
theorem c1186trr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trr.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1186trl c1186trr (by decide +kernel) c1186trl_closed c1186trr_closed
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 25068937457
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfd3ff00c100c3c3033f03c1
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff30cc3f300f80fe0ff8c3f
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 25068937477
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f80fefff43fd3ff403e33f40c10f04cfc00c3c303ff3cfd
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330fcc330ffbffef0cfc3f
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 2028945237
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33333c03e0ffb3fe03070c100c3c30c030cfd
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 2028945397
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00f83fe30cc0c100c3c30c030cfd
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 2028945497
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33333c03e0ffb3fe03070c100c3c30c0f0cfd
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 2028945557
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33333c3fe00fb03ecffb0c1330703c00c3c300304cfd
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 2028945597
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3333c03e0ff8c33f0f00c100c3c30c0f0cfd
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 3309265217
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c03e0ff8c33c0f4cfd00c3c300304cc2
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 3309425217
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33333c3fe00fb03ecffb03d33f40c100c3c30c304cc2
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 3309585217
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30b0c233f40fdc3f400200f40c1c307c3000c0c30000703d
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cf333f00f30cc00f033c3fecff8fc20f0b3c200f8033
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 3310065217
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f4033d30cf400c1000c0f03000c04c03d
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c30330c33c003e0c3080cc20f30803fe
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 3310385217
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333c03e0ff8c33c0f4cfd00c3c300304cc2
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 3310865217
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032f0f4cfdf3f40c1c30700100c3c30300703d
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffff8c33f03c3fecff8cfef3c803ef3f8ffe
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 3311025217
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbcfd33cb03d00c3c300304cfd
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fffef0f83fe3ff8c33
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 3311185217
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cfdf3f403203070c100c3c30c00703d
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc0f333cffe00f83fecffbffe
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 3311665217
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fdcff70fd3f0703d33f70c10f0700100c3c3003073c1
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc330ffb3fe303c03e03fb3f233c83f23fcb0fe
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 3311825217
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c03e0ff8c33c0f4cfd00c3c300304cf2
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 4588945217
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33333f03e0ffb3fec304cfd00c3c30030403e
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 5869265217
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203f70fd33f40c100c0c30f0c30c1
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc33c03f3fe3f0803e0ff8033
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 5869425217
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0b0fd33f43c203070c100c0c30f0c00fd
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc33c03cc0fcff803303fb0fe0ffb033
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 5869585217
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0fd33f43c203070c100c0c30f0c00fd
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f00f033f0cf00ccc3300f83fecff800f
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 5870065217
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfdc03f43f010030700c103c070f01000c030303c0c0cf01
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f00330c0ccc00f000f803fe00f0b03c230f0b03fe
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
