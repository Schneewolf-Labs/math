import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c1221M : Machine 4 := unpackMachine4 3886775477
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdc3c7c3103c7c0dfcf333c3cf3c3c00c0c3c0cf0c31
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03ccfe03fb0fef3fb3f23fcbcf2f0c8cf20fcbff2
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 14126775477
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef3f8cf23337ccdf0cbcf2
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 16686775477
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f0fcbc3233c8cfef037c3103c7c3c00c0c3c0cf0ccd
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 1342775477
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337c0d33340f1c3f3c31c3c7f3cccf0f3cf0f003000f0c3c0cf00fc
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cff3f80cf0f3cc3e3fcbff20fcbc3233cbcf2cfc8cfe
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 2622775477
noncomputable def c1225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf0f033c3cf3f3000c03303cc0c3c
noncomputable def c1225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfc340cdc337ff1fcc40f1f3c7c0d
noncomputable def c1225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1225tll c1225tlr
noncomputable def c1225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2fcc8cf2f3cbfcd0f373cd3f37c32
noncomputable def c1225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffeffc8cfef3fbffe
noncomputable def c1225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1225trl c1225trr
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1225t⟩
theorem c1225tll_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tll.values = true := by
  decide +kernel
theorem c1225tlr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tlr.values = true := by
  decide +kernel
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1225tll c1225tlr (by decide +kernel) c1225tll_closed c1225tlr_closed
theorem c1225trl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225trl.values = true := by
  decide +kernel
theorem c1225trr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225trr.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1225trl c1225trr (by decide +kernel) c1225trl_closed c1225trr_closed
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 7742775477
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337f0d3337ff103c7cf1f037c313cf3f3cf0f00300cc0c3c0cf3f31
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3ff8cfef3fbffe3fcbcf20fcbf32ff37c3233cbff2
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 9022775477
noncomputable def c1227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313cf3f3cf0c7c3c00c003c30f033c
noncomputable def c1227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c34f0dfc34c0d03c7cf1ffc7c0d
noncomputable def c1227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1227tll c1227tlr
noncomputable def c1227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2fcc80f233cbc323f37fcd30c8f32
noncomputable def c1227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffff83cf3f3fcfe3fcbff233f8ffe
noncomputable def c1227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1227trl c1227trr
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227tll_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tll.values = true := by
  decide +kernel
theorem c1227tlr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tlr.values = true := by
  decide +kernel
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1227tll c1227tlr (by decide +kernel) c1227tll_closed c1227tlr_closed
theorem c1227trl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227trl.values = true := by
  decide +kernel
theorem c1227trr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227trr.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1227trl c1227trr (by decide +kernel) c1227trl_closed c1227trr_closed
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 14142775477
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c3103c7c0d0cf0cfc00c0c3cf0f3cfc
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff33fbcfe33c83f2f0f8cff
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 15422775477
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337c3103c7c0d0cf0f3c00c0c3cf0f3f3c
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffc3f2f0c8cf2f3c8cfe
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 16702775477
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfe33c83f2f3f8ccd03c7c0d0cf003030f3c3cf0c7c32
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 20542775477
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd0fc7c0df0c4ffcfff00f1fcf033c3cf0c3c00c03f0f0f03fc
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3ff8cfef3fbffe3fcbcf20fcbc323f37fcd33cbff2
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 21822775477
noncomputable def c1232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c033030f033c
noncomputable def c1232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337f0d3337ff103c7cf10fc7c0d
noncomputable def c1232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1232tll c1232tlr
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcffe33fbcfefff8ff2f3c83f2fcc8fcdff37c3233cbff2
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232tll_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tll.values = true := by
  decide +kernel
theorem c1232tlr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tlr.values = true := by
  decide +kernel
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1232tll c1232tlr (by decide +kernel) c1232tll_closed c1232tlr_closed
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 72375497
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf1cf3c730f1003c430f1033c4c03c00cf00330000c0c03030cc0c33c
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c30c330f3b3003cc30c3ccd00fc80ccdc033430cdc333403ce
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 75575497
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd33c40f1c3c7cf1fcf333c3cf303c00c30300cf0c31
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3ff3b3ce3f38c03c33800e0338ff20fcb3f2ffc83ce
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 88375497
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d6ec715000e3bb1c54003b2ec71500015bb0a0400000032810000cbb0a04003800371504e1765eac00005d8e99c04e001deac0138000058c000000006020b40000180000001ba6701385eb7ab0
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26cbb20ec009d6ec83b0026000e0ec0005eb764e9c16000100c0098eec83b04e001dd8b8000006538200017614e08009b2f5bc100263bb2f040098ef5bc100275bd6f040005d9764e
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2681536002977) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17adeecb8077adeacbd477ad6ec65d83bb00018000), (unpackWindows 4 3 5 0x2609c27058000), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2681536002977) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 91575497
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf4bdef44003def7bd1000f9bd2ec413d8079bb1000f7a5ef440000003281000e000dc54138000058c000000006020b40000180000001ba6727058003ca1
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9c16000100c009800383b00263cb370800066f464e00263cde9b800052f7a1e00017bde8780005ef438200017a30e0800052f438200017a5e878138007962e
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf23cdef7bd2f7bd2f9bd00018000), (unpackWindows 4 3 5 0x2609c27058000), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 2) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 104375497
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ccd03c70f133c733c3cf303c00c30300cf3f3c
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cffefff8c03ffc83fe0fcb3f23fcb3fe
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 107575497
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd33c40f1c3c7cf1fcf333c3cf303c00c30300cf3c31
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fffb3fe3ff8c03f3fbc3e33f8ff20fcb3f2ffc83fe
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 129975497
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2330f30d0334ccd0cf00f100c0c300cc300d
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 197175497
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30f00e330cff20fcb3f2ffc8ccd03c70f13cf00300cf333cfcf3ccd
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 222775497
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2f33703230340f1c3c4ccdfcf333c3cf303c00c003c0cf0c31
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3fc0ccc3cc0fc030c0cf03c33b00e0338ff20fcb3f2ffc8c03
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 229175497
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40cf1ccfc33ff000cf03f30cc3c00330000c330300ccc33cf0
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c30f30cc03e30cf8cf3e30f34cfcd0c3340ccd0f33403f2
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 245175497
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0f3fe330f33e0fcb03ec3f83cd03c4ccd3fc00300cc0cf00cf0fcd
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 254775497
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fcb03e03c40300cf0ccd
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 1537975497
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30cff20fcb3f2ffc8ccd03c70f13cf00300cf333cfcf3ccd
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 2817975497
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034ccd00c40f1c3c733c3cf303c00c003c0cf3f3c
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30f00fc00cc03330cff2ffc83f203cb0f2cfc8003
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 7937975497
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3cccd0fc8cc30cf00f100c0c300cc00cd
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 14337975497
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40cf1ccfc33ff000cf03f30cc3c00330000c330300ccc33cf0
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33f33cfc30c30f30cc03f30f34cfcd0c3340ccd0f33403f2
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 2) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 20737975497
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fcfc30fc8cc3c0fc3cd03c4ccd3fc00300cc0cf00cf0fcd
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 705975497
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cc3f23337ccdf0ccf3cfcf3c3c00c3c300cf00f1
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 773175497
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c7c0dfcf3c3103c433cccf0c3c00c303cf0f0f3c
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfcce30cfc333fcbff2f3343f2cfc8cce
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 805175497
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333cccfe33343f2f3fbc3103c7c3c00c0c3c0cf3c0d
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 869175497
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3f3343f2f0fbf3c03c433c00c3c303cf0ccd
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 3457975497
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f0fc8cf2f3cbc33f03703103c7c3c00c0c3c0cf0ccd
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 9857975497
noncomputable def c1255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfc0f30ccccd0fcbc33303433c03c4c3c00c003cf0f3c0d
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1255t⟩
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  decide +kernel
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 14977975497
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc3ff3343f233cff3c03c433c00c3c303cf0ccd
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 22657975497
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cf303c40300cf0ccd
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 3585975497
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3333cccdcc340cd0fc83fc03c433000c0c300cf300d
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 15105975497
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc0cf0f3c00c3c30f0f3f3c
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccff0fcbc3303c4ccdf334cf3
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 15297975497
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f0f3c00c3c300cf3f3c
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcf3f3343f233cfc3f
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 229175597
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c03e0cf8fcd33343cd0fc80f13fc033c3cc003030c033033c00cd
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 18625975597
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337ffcfcf3cfc03c433c30f3c3cf3c0030f0c3f30ffc0f3c
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcfff03fcf3ffcfccff30ffcf3ffcff330fcbc3303cfc3f
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 837175597
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf303c0cf30f000c3030ccc33f0
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf13fc40f1c3f03fccff0cf1
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1263tll c1263tlr
noncomputable def c1263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bf0e333bc0e3f343f23038f0e
noncomputable def c1263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf33f3bfce03cfcf3
noncomputable def c1263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1263trl c1263trr
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263trl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trl.values = true := by
  decide +kernel
theorem c1263trr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263trr.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1263trl c1263trr (by decide +kernel) c1263trl_closed c1263trr_closed
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 843575597
noncomputable def c1264tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c7c33c0c0c7303100cf3033c000c0c03cf00f0c33c
noncomputable def c1264tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20003803f2c0fc8c3f2f00c8c0f20c33730cd000cbc0f2
noncomputable def c1264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1264tll c1264tlr
noncomputable def c1264trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ce0c3cc00cec0338c0ceccc38f30e3c03bf00e0cc3bf30e
noncomputable def c1264trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3c33ccccf33c3cff0f3033cfccf3
noncomputable def c1264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c1264trl c1264trr
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1264t⟩
theorem c1264tll_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tll.values = true := by
  decide +kernel
theorem c1264tlr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tlr.values = true := by
  decide +kernel
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1264tll c1264tlr (by decide +kernel) c1264tll_closed c1264tlr_closed
theorem c1264trl_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264trl.values = true := by
  decide +kernel
theorem c1264trr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264trr.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c1264trl c1264trr (by decide +kernel) c1264trl_closed c1264trr_closed
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 869175597
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03cc3f23334fcd30fbff00cf3f3000c3c30f3c00f1
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 3457975597
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f1c3c400d3cf303100c0c3c0cf3331
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3303cf0f33c83f2fc34ccdf334ff2
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 14977975597
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc3f23334fcd03cfff00cf3f3000c3c30f3c00f1
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 78791257
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30fc800e0c38c0d333403100c000c03c40f2
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 78791297
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c30e000cccd00c000c03c43f2
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 1422791217
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c3f20c380ce0034ccd00c0c3103c4032
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 1486791217
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c00f0c380ce000c0320fc80f100c0c31333400e
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 1550791217
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c380c3333403003c43f2
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 718791337
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f20c380f100c000c3030ccd
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 718791437
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3f20c380f100c3c3030f0ccd
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 718791497
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23337ccd0fc80f100c3c3030f30f1
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303ccf0effc830ecc3bf0e
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 718791537
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30c380f33f343f133343f23ff0cfc0ff0c3c00c03f003f00f1
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 2062791217
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc00f0c380ce00ccccd0fc80f100c0c31303400e
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 2126791217
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f334c320fcb0f100c3c3103c4ccd
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc0cc0f3c3ccf0e303830ecc38cce
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 14990791217
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30e03ccccd00c3c3003c43f2
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 1566791217
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300c03030030c03f2000c000f10c334030e
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 8542791217
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfce00cc30e3cc83f23338fcdffc4ccd03c4030f0c7f31f3c4c32
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 21342791217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3c43f1ffc7f3100c00f0f0c40f1
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce00cc30e30c8f320fc8cce
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 15006791217
noncomputable def c1283tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f15bdef7f0bc56000dfc2f15806f7f0bc5637bdfc009d8dfcae000000000602f158000180027601f2b8009dbdfcae0
noncomputable def c1283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194e080048f95e6d0012fe579b53788defe2d000e000d8553788003e2d4de201bf8b5378bdefe2d
noncomputable def c1283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1283tll c1283tlr
noncomputable def c1283trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26e000e2cc00057984834de2000163c09bbdfcc460001caf309809b807cc46026e37f31180000d92483
noncomputable def c1283trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26efe563cc004f2bcbe3026e3e563cc0048f98ddf4de201f175d3788dfc5d74de2f7f175c004bf98ddf
noncomputable def c1283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208404939) c1283trl c1283trr
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 444702) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe578f7f06fe007c7f2a3e55ef78def00de01b00018000), (unpackWindows 4 3 5 0x26e9bc40048000), c1283t⟩
theorem c1283tll_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tll.values = true := by
  decide +kernel
theorem c1283tlr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tlr.values = true := by
  decide +kernel
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1283tll c1283tlr (by decide +kernel) c1283tll_closed c1283tlr_closed
theorem c1283trl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trl.values = true := by
  decide +kernel
theorem c1283trr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283trr.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208404939) c1283trl c1283trr (by decide +kernel) c1283trl_closed c1283trr_closed
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 444702) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 7717191297
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10334fcc03c4cf133c0ff000c0c303cc0ccc
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf0fc833e0f34fcd0cc83fe
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 16677191297
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0f3403cd30f3430cd3cfc7f3f1cc33400f13cf33f3cccc3c000303c0c030f00cf3033f1
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03fffffe303ff3ffe03ff83ffe3fff8c33ecc0f8033effcc83f32cfcc8ff3200fcbc33e
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 2) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 20517191297
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf13fc4ccc00c0cf03fc0fcc
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc33e3f343320fc83fe
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 21797191297
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf13fc4ccc00c0cf03fc0fcc
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc33e3f343320fc83fe
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 23077191297
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd3fc40f133c7c0d3330ff0ffc0cf000c3c30f3c0fcc
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3fe0cf8f3ec0fc3f23fc83323f37fcd33c8c3e
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 8997191497
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0d03c4cf13fc4ff033f0f3000c0c3033c0ffc
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf0ffbc0ffc3c3f200f8fcd33343cd0cc833e
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 10277191497
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13fc4cfc3ff00f1f3c0ff000c3c3033c3ff0
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cf3e0ffbc0f0fc8c3e0f34fcd0cc833e
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 15397191497
noncomputable def c1291tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f0fcfc03ff03c3c3f0f0000c3f0300c3c033f0
noncomputable def c1291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cdfc03430cd3c33433f10cff03ffc003c43ff1
noncomputable def c1291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1291tll c1291tlr
noncomputable def c1291trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fbffcd03cc803f203f343fcd0cf34f3cdfcf34ffcd
noncomputable def c1291trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff03ff8f0ff3cffc3f3e0ccf8f33e03cf8ff3e
noncomputable def c1291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1291trl c1291trr
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1291t⟩
theorem c1291tll_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tll.values = true := by
  decide +kernel
theorem c1291tlr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tlr.values = true := by
  decide +kernel
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1291tll c1291tlr (by decide +kernel) c1291tll_closed c1291tlr_closed
theorem c1291trl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trl.values = true := by
  decide +kernel
theorem c1291trr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291trr.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1291trl c1291trr (by decide +kernel) c1291trl_closed c1291trr_closed
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 20517191497
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf13fc4cfc00c0cf03fc0ffc
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc33e3f343320fc83fe
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 21797191497
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf13fc4cfc00c0cf03fc0ffc
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc33e3f343320fc83fe
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 110791237
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff3e330f33effc833e3cfb3f2f3343f2c3c4030c0300f13334ff2
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 110791297
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbccd0fcb0f100c300c03c4ccd
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c003330cf3effc833eccfbf3e
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 110791597
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fc833e03c4030c0f0ccd
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 14254791217
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c30f0c700d
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccc3f30ccfe0cf8f3efcfbcfe
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 14318791217
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcbccdc0c83f203c70f100c3c3030c4ccd
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc330ff0fe300ccc33cfbf3ec0f833eccf80fe
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 1582791217
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccc3f30cf3e0cfb33efcf8ff20fcb3f2333403003c70f1f337ff2
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 14574791217
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d30c4f3103c7cf000c3c30fcc3ff0
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f330cfc330fc33e3f340320fc80fe
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 750791257
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f034ccdf33703100c3c30f0300f1
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fcfbc3333cc33e0fc8c3ef0f8f3e
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 750791337
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf333343f20cfbc0c00c000c30300f1
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 750791357
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc3f200f833e03c4c0d00c3c30f030ccd
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 750791377
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf33cfbc3e0cfbf3e0fc8ccdf337c0c00c3c3003c4c3e
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 750791437
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30cf8f3efcf8ccdf337c3c00c3c3003c43f2
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 750791497
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff3e0cf8f3ef0ccccdf337c3c00c3c3003c43f2
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 750791537
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc33e33ccfcd0fc4ccd0fcbffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 750791557
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30fc833e03c4030f0f0ccd
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 14894791217
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3337ccd0fc80f100c3c30f0c7c0d
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3cccfe0cf8f3efcfbcfe
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 14958791217
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef337c320fc80f100c3c30f0c4ccd
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cfcfe3cfbf3e33fbc33
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 15022791217
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc3f3cfbf3e33cfccd0fc80f100c3c30333433e
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 1070791437
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3e33cc33e3337ccd0fc8f3e
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 126791297
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c033e0000c00c3003c430cd000c0000c00c3003f2
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 2) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 1598791217
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c33e3f343f2030c0f10fc40f000c03300fc0ccd
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 766791237
noncomputable def c1315tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ea4000d57009d0003bd0d474000ef413a9000355c027401de4d131d0077934000000006024a50000180d494000143231d0077934
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd49e000e8d40000003281000e000e85752500036a902623bb75d13188eedd744ea201d35923a88074d6400123bb75d23188eedd74
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208438116) c1315tll c1315tlr
noncomputable def c1315trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2743bb7b1a3a9006d7aa4ea401d32fa3a90074cbe000001d32780000eedea64ea201ddba63a880776e900000194e093a9006d7aa
noncomputable def c1315trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c6376f63ac004ddbd8eb026376f63ad318ddbd8eb02743a6632d31d0e998cb8c743bb7b180000e99483000176f520e31d0e998cb
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313470340806) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208448745) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7700e83bb40018000), (unpackWindows 13 3 5 0x463a4c7404ea3a927528ea29d46318a6310263a9280048000), c1315t⟩
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tll.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tlr.values = true := by
  decide +kernel
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208438116) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trl.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315trr.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313470340806) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 2) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208448745) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 766791277
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c8c0f2003c7300d0c334f0ccfc333f00c000c0f00c0cc333031
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3fc3cc0cf30cfcfc0fe0c3cc033e300fbc03e303f8f0f3
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 2) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 766791437
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfcd03c4ccd0fcbff030f3f3000c3c30f3c0f3c
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 15038791217
noncomputable def c1318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc33e3f343f203cfff003c7f3000c3c30f3c0ccd
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  decide +kernel
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 3845199257
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c3f200c80f203380f1303403100c000c30c4ccd
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 3854799217
noncomputable def c1320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c0f20fc80ce3034ccd00c0c3103c4032
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1320t⟩
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  decide +kernel
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 3877199257
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303203cbccdf034ccd00c80f1c3c703100c0c0c30c4c0d
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3cf0fc03cc0f0c3c0fec3fb3f233c83f23fc800f
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 3877199277
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c8ccdf33403203c70f100c0c0c30c4c0d
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f00f0c3f30f03fb0fe0fcb3f23fc800f
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 3877199437
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c3f200c80f203f80f13034c3c00c3c3030c4ccd
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 3877199477
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f13034c3100c0c3cf0f3c31
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfe003c0fef0c80f20fc8cfe
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 3886799217
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbccd00cb032c3c4c0d00c0c3103c4ccd
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cc0f0c3f30fc3f800fcfc8ff203fb00f
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 5185999437
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c0f000fc003c400f0000c030303c0c0003c
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0030c03c300c3c0ff20c33433cd00fc80303
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 5317199217
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f00380c3333403003c43f2
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 5989199217
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e03ccccd00c3c3003c43f2
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 10245199257
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43313cc403100c000c0c30c31
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0ce003c0f23c34ccd00c83f2
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 10277199237
noncomputable def c1330tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf33f3cc0cf30c0ccf033333cc3cc30330cccc33c0f0000c0c0f0c0033f30c
noncomputable def c1330tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30c8cc32cc337f3f10c3340c32ccfc700f10cfc7f331cccc4f331003c4f3f1
noncomputable def c1330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1330tll c1330tlr
noncomputable def c1330trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fb3cfe333f80cfec33fbccfe30fc803f2c0fc8fc320f0cb3c32ff0cbc3f2
noncomputable def c1330trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30ff0c3c030f3fffbfffec0c3fcffe0fffb0ffeff3f80ffe33ffb3ffe
noncomputable def c1330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c1330trl c1330trr
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248882) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1330t⟩
theorem c1330tll_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tll.values = true := by
  decide +kernel
theorem c1330tlr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tlr.values = true := by
  decide +kernel
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1330tll c1330tlr (by decide +kernel) c1330tll_closed c1330tlr_closed
theorem c1330trl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330trl.values = true := by
  decide +kernel
theorem c1330trr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330trr.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c1330trl c1330trr (by decide +kernel) c1330trl_closed c1330trr_closed
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248882) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 10277199277
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3032300cbc032cc0343331003c430cd3c0c4330ccc0c4f00c000c3300cfc033f031
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3003fc00ffc3fb30fe3c3f80cfef03f803f2303f80c323c0cbf032303c830fe
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 10277199437
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3f203f8fcd03c4ccd00c8c3130f0f3cf3c0030f0c3f30ffc0f31
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 10277199457
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c33fe3c03c303e030c803f2033fbf00d003c4f0f13c3f000303c0c0333c0ccc430cd
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 10277199477
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03c030f0c0f8f0f200fc80cfe0c33400f1fc034333c000c0f0300ccc40c32
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 2) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 10990799217
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c4f3103c7cf000c3c30fcc3ff0
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3cccc0f0c3c0fe00c83f200f8c33
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 14273999217
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0c0c03f03c83cd3f343f203340f13034cf000c0c303fc0ccd
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 14606799217
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd30c4f3103c4cf000c0c303cc0ff0
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc30300fc3f20f34fcd00c80ce
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 14638799217
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ff030c4f3133c3cf000c3c30fcc0ff0
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0c0cc3f0cfc3f20f34fcd00c80fe
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 14913999217
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1f034ccdf3c0ff000c3c3033c3ff0
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cccc3f0cfc3f23f37fcd33c8ff2
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 14977999337
noncomputable def c1340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f333fcc3c30c0cf033f0cffc3cf03fc3f3000c3c3033c000c
noncomputable def c1340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f33cc3f20cccfcdf3343cdff34ff3
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1340t⟩
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tl.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340tr.values = true := by
  decide +kernel
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 14977999537
noncomputable def c1341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1fff00f10ff0cfcf3f0ffcffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f33cc3f20cccfcdf3343cdff34ff3
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1341t⟩
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tl.values = true := by
  decide +kernel
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 15365199437
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcccd0fc83ce03f00f100c3c3030f0cf1
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 15397199437
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4cfc00c3c30f0f3cfc
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffef3343f20ffbffe
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 15397199477
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c7cfc00c3c3033f00f1
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe0fcbc3e0ffbffe
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 16645199257
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf203cb0f230c8ccdf337c3230340f1c3c403100c300cf0c7c0d
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cfcc3ff0ff33f00fcccef338ff20fcb3f2ffcb03f
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 16645199337
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f00cfc03f23c0c830f23c33800f13c037c00c000c0f030fc0c430cd
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 2) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 16645199537
noncomputable def c1347tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c4f00dfc037c03c000c0f0f0fc3c3f031
noncomputable def c1347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cbf0320c3cbf3cdfc33433cd3cf34f032
noncomputable def c1347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1347tll c1347tlr
noncomputable def c1347trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fff0ce0c0fff3f200fc833f23cfc8f0ce
noncomputable def c1347trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f00cfc333f3ccfc0f3f
noncomputable def c1347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1347trl c1347trr
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1347t⟩
theorem c1347tll_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tll.values = true := by
  decide +kernel
theorem c1347tlr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tlr.values = true := by
  decide +kernel
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1347tll c1347tlr (by decide +kernel) c1347tll_closed c1347tlr_closed
theorem c1347trl_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trl.values = true := by
  decide +kernel
theorem c1347trr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347trr.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1347trl c1347trr (by decide +kernel) c1347trl_closed c1347trr_closed
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 2) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 16654799217
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f230cbc3233cbc0d33340f100c3c31c3c7ccd
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffc3f0cff33ff33b03f3fcbff23338c3f
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 16661199237
noncomputable def c1349tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ccfc030c3c330f000c033003c03f0
noncomputable def c1349tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdffc7c0dfc343f1fcc40f1f3c4ff1
noncomputable def c1349tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1349tll c1349tlr
noncomputable def c1349trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fcbf323f37fcdf0c8cf2
noncomputable def c1349trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfffcef3383ce3f38c3f
noncomputable def c1349tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1349trl c1349trr
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1349t⟩
theorem c1349tll_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tll.values = true := by
  decide +kernel
theorem c1349tlr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tlr.values = true := by
  decide +kernel
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1349tll c1349tlr (by decide +kernel) c1349tll_closed c1349tlr_closed
theorem c1349trl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trl.values = true := by
  decide +kernel
theorem c1349trr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349trr.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1349trl c1349trr (by decide +kernel) c1349trl_closed c1349trr_closed
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 16661199257
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf0cb0f1f034ccdfc33c3100c030c3c300f1
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33fffc8ccef3c83f23fcbcce
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 16661199277
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbc3203cbccdf034ccd30cb0f1f0c40f13c300300c3330cfc30c0d
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33ff33bff2333b3f2f3c83f23fc803f
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 16661199337
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f0cfc33c0c00c000c303030c
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337c0d03c7cf1ffc7f0d
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1352tll c1352tlr
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f3f3bfcef0fccce3fcbff2f3cbc32fcc8cf20fcbcce
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 16661199377
noncomputable def c1353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4f0cfc30c313033c0c00c0330003030c
noncomputable def c1353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdffc7c0dfcc40f1f3c7f0d
noncomputable def c1353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1353tll c1353tlr
noncomputable def c1353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bff20038c0ef3c83f2f0cbf3233c8ff2
noncomputable def c1353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfffce333bcce3f38c3f
noncomputable def c1353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1353trl c1353trr
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1353t⟩
theorem c1353tll_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tll.values = true := by
  decide +kernel
theorem c1353tlr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tlr.values = true := by
  decide +kernel
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1353tll c1353tlr (by decide +kernel) c1353tll_closed c1353tlr_closed
theorem c1353trl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trl.values = true := by
  decide +kernel
theorem c1353trr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trr.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1353trl c1353trr (by decide +kernel) c1353trl_closed c1353trr_closed
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 16661199437
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00dfccf3f031003c4333c000c0f0f0fc3c0f33c
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2fcf34f032fc0c833cd0c334f0cdfc334f3cd
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1354tll c1354tlr
noncomputable def c1354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f3c33bf0ce0c0fcf3f2fc3c803f20cfcbf3f2
noncomputable def c1354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f00cfc333f3ccfc0f3f
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trl.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354trr.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 2) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 16661199457
noncomputable def c1355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4f3c00c03300cf3f3c
noncomputable def c1355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337c0df3c4ff1ffc7f0d
noncomputable def c1355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1355tll c1355tlr
noncomputable def c1355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338ff2ffcbcf2f0cbf3233c83f2
noncomputable def c1355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0f38fceff3bc3f
noncomputable def c1355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1355trl c1355trr
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1355t⟩
theorem c1355tll_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tll.values = true := by
  decide +kernel
theorem c1355tlr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tlr.values = true := by
  decide +kernel
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1355tll c1355tlr (by decide +kernel) c1355tll_closed c1355tlr_closed
theorem c1355trl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trl.values = true := by
  decide +kernel
theorem c1355trr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trr.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1355trl c1355trr (by decide +kernel) c1355trl_closed c1355trr_closed
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 16661199477
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1f037f3c00c033c3cf3c31
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0fccce33cbcf20fcbcce
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 16661199537
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff00fc33f3cfc0cf0f3c00c00f00fc3f3c
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0d0fc7ff1f0340f1fff3c31fcc7cf1
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff233cbcf20fcbc32f334fcdff37f32
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfffce333bcce3f38c3f
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 16661199577
noncomputable def c1358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4f3c00c03300cf3f3c
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f334fcdff37f0d3037c0d3c34ccd
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1358tll c1358tlr
noncomputable def c1358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce0fc8ff2ffc8cf23ccbf3203cbcf2
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff338fceff38c3f
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1358t⟩
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tll.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tlr.values = true := by
  decide +kernel
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trl.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 17048399217
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc37ff1f0340f100c3c31fcc7cf1
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c32f0c8fcdfc34ccdf337fcd
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1359tll c1359tlr
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f000c03ff0fcfce333bcce3fc8cf2f3c83f2ffcbfce
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 17688399217
noncomputable def c1360tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c43f1ffc7f3100c00f0f0c40f1
noncomputable def c1360tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbfcd30cbccd3c37f0d3334fcd
noncomputable def c1360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1360tll c1360tlr
noncomputable def c1360trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33bff233383f2fcc8cf2f3c8ff2
noncomputable def c1360trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3fff3803300ffc3f
noncomputable def c1360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1360trl c1360trr
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1360t⟩
theorem c1360tll_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tll.values = true := by
  decide +kernel
theorem c1360tlr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tlr.values = true := by
  decide +kernel
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1360tll c1360tlr (by decide +kernel) c1360tll_closed c1360tlr_closed
theorem c1360trl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360trl.values = true := by
  decide +kernel
theorem c1360trr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360trr.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1360trl c1360trr (by decide +kernel) c1360trl_closed c1360trr_closed
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 16670799217
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f333bccef0ffcf2f0c8cf2f034030f0c40f133343f2
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 16677199257
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3ff0fccfef3c83f2f3fbc32f034ccdf0c4030f03303103c4cf2
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 16677199277
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf2c0c8ccdf337c32c3c7c3103c7c0c00c0c0c30c7c0d
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccff0fe33fbff2cfc8ff203fbcfe
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 16677199337
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3ff0fccfe33c83f2f3f8ccd03c7c0df0300300030c0cf0c7c32
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 16677199357
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbc0d33340f100c3c0cf0c4c0d
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0ffcfe33c83f233f803f
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 16677199377
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf337c32f0c40f100c3c30f033c0d
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33fbcfe0fc8c3ef0f8c3f
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 16677199437
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f034ccdf337c3100c3c30f0f00f1
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcfef3c83f233f8c3f
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 16677199477
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fc33ff3f83f233f8c3ff0cbc0d3337c3100c3c3c03c4cf2
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 16677199537
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0fc7c3103c7c0d3ff3cfc0ff3c3c00c03f033f3ffc
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffcfe30fc33fffc83f23fc8cf2ff37c32f3c8cfe
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 16677199557
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf23337ccdf0c80f100c3c3cf0c7c0d
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0fc8cfef3fbc3f
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
