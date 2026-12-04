import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2222M : Machine 4 := unpackMachine4 5836957457
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c7c3d03f7cfc00c0c3033f00f1
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcf00f333f3f300cf0330fccff3
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 8396957457
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f3f00f1c3c4f3cfcf033c00c0c30ccf0cfc
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3f33fcfff3f03b03303f70fd30383f3
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 12236957457
noncomputable def c2224tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc030fccf3c33f30cc3c333f0cccc33c300ccc33030000c030300f0c03f30
noncomputable def c2224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf400fdfccf7fc3d3ccf4ff3dfc0f400f13c0f4f3fc0f3f0fcfc3fff0fc3d
noncomputable def c2224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c2224tll c2224tlr
noncomputable def c2224trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cccc33000cc300e0f038c03333ff4c3fdfcff4ccfdfc3f40cfdff3f7fffd
noncomputable def c2224trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf0f33c30cf3c33cfccf0cc3c0c0f00c3c33f333ccc03f30ffcc3f0f
noncomputable def c2224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c2224trl c2224trr
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2224t⟩
theorem c2224tll_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tll.values = true := by
  decide +kernel
theorem c2224tlr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tlr.values = true := by
  decide +kernel
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c2224tll c2224tlr (by decide +kernel) c2224tll_closed c2224tlr_closed
theorem c2224trl_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224trl.values = true := by
  decide +kernel
theorem c2224trr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224trr.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c2224trl c2224trr (by decide +kernel) c2224trl_closed c2224trr_closed
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 16076957457
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f1f0f7cfc00c0c3033f00f1
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffff333ff3f3303b0330fccff3
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 17356957457
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c7c3d03f7cfc00c0c3033f00f1
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffff333ff3f3f03b0330fccff3
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 18636957457
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd303b0fdf0f40fd33f7cfc03c7c3000c0c3033f30f1
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 21196957457
noncomputable def c2228tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff0ff0ffc0cfcf3c03f000c0c3033c33f0
noncomputable def c2228tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4ff1ffc7c3dc3c43f13ff3ffc03c73f1
noncomputable def c2228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2228tll c2228tlr
noncomputable def c2228trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcec0ccccef338fce3ff7ffdf3f43fdcff4c0e
noncomputable def c2228trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ffc0ff0ffcfccff3ffcccff
noncomputable def c2228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2228trl c2228trr
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228tll_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tll.values = true := by
  decide +kernel
theorem c2228tlr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tlr.values = true := by
  decide +kernel
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2228tll c2228tlr (by decide +kernel) c2228tll_closed c2228tlr_closed
theorem c2228trl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228trl.values = true := by
  decide +kernel
theorem c2228trr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228trr.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2228trl c2228trr (by decide +kernel) c2228trl_closed c2228trr_closed
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 22476957457
noncomputable def c2229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1f3f0ffc00c0c3033f3ffc
noncomputable def c2229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc3f7cfd0ff7c3dcfc4ff1ffc40fd
noncomputable def c2229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2229tll c2229tlr
noncomputable def c2229trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcffcec0cc3f3333bccefff4c0ef038fce
noncomputable def c2229trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffffcf03fc3ffcff
noncomputable def c2229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2229trl c2229trr
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2229t⟩
theorem c2229tll_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tll.values = true := by
  decide +kernel
theorem c2229tlr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tlr.values = true := by
  decide +kernel
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2229tll c2229tlr (by decide +kernel) c2229tll_closed c2229tlr_closed
theorem c2229trl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229trl.values = true := by
  decide +kernel
theorem c2229trr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229trr.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2229trl c2229trr (by decide +kernel) c2229trl_closed c2229trr_closed
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 25036957457
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f7cfdc3c7c3d03f4ffcfff0cfc00c0c30f3f00f1
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcff3ffcc3f3303b033cfcccff
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 716957477
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3c0ccc0ef0383f303f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 10956957497
noncomputable def c2232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cff3ffcc3f3f03b033cfcf0fdc3c40fdf3f003030c0cfc03c4c0e
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2232t⟩
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  decide +kernel
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 3276957537
noncomputable def c2233tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fccc0f0c0fccc3f00ff0000c330300cfc03ff0
noncomputable def c2233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc73ffc003c4cffc0cff333fc03ff03ffc
noncomputable def c2233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c2233tll c2233tlr
noncomputable def c2233trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff38300e0cf380ffdc03f4c0fdc0ff70ffd
noncomputable def c2233trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc0cf30f3c0ff3303ccc3f30cfcccff3
noncomputable def c2233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2233trl c2233trr
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2233t⟩
theorem c2233tll_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tll.values = true := by
  decide +kernel
theorem c2233tlr_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tlr.values = true := by
  decide +kernel
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c2233tll c2233tlr (by decide +kernel) c2233tll_closed c2233tlr_closed
theorem c2233trl_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233trl.values = true := by
  decide +kernel
theorem c2233trr_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233trr.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2233trl c2233trr (by decide +kernel) c2233trl_closed c2233trr_closed
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 16076957537
noncomputable def c2234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f400f103fc7303d3c3f033fc000c3303003fc00ffc
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc33f3303fcc3ff0cf383fceccff73ffd0c038c033
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2234t⟩
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tl.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 17356957537
noncomputable def c2235tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10d54e37db4000a01c6f50a86c6fb9a86a1b1bee6a10d50e37db400011bbc6000000e3779400000000600a8380001806a0e00006000004e37794
noncomputable def c2235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5350000f27400000032810001778ca040540003c9d536a000e39005adf738f4000bb9c6f51aa6ee71bd4016a000e3914dadf738f4
noncomputable def c2235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1831401364436) c2235tll c2235tlr
noncomputable def c2235trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1500000e0da86807155e2a1bb9c5579a86ee7155e000b1bbd039aa6c6fb44e53517dcfad4002800040e6a9a0001038a86807155e
noncomputable def c2235trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x535138ddbbd0d500036c743557dcdb1d4d40e376ef6a9bb9f6a8c0540e376bf000a01e6a8daa68079aa3000bb9f6a8c0544e376bf
noncomputable def c2235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431297852291) c2235trl c2235trr
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22648667829) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46fb9c6e38defb9ee7100e31bbc0018000), (unpackWindows 8 3 5 0x6a9ad434a86a1aa535002a00028000), c2235t⟩
theorem c2235tll_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tll.values = true := by
  decide +kernel
theorem c2235tlr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tlr.values = true := by
  decide +kernel
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1831401364436) c2235tll c2235tlr (by decide +kernel) c2235tll_closed c2235tlr_closed
theorem c2235trl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235trl.values = true := by
  decide +kernel
theorem c2235trr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235trr.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431297852291) c2235trl c2235trr (by decide +kernel) c2235trl_closed c2235trr_closed
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22648667829) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 4556957557
noncomputable def c2236tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32637bdf5190b806f7d4000e37bdf5005980037d400000000600a838000180520e00006020a980037d4
noncomputable def c2236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa01beb360a40003a9d0000f7bea740000003281000ef7bdf500c9bdef7d4002ef7bdf500540003a9d
noncomputable def c2236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3101620180) c2236tll c2236tlr
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x18f7d670c0003df5bb30320000d4fd90500759a3000037d585c00280759a3032037d6eae0a40000383001801be1580540000383000a00010380063defacd032037beb740003defadd641400010380003df5383
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719329553101) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3def1bde01bc0018000), (unpackWindows 7 3 5 0x640006320a829002a00028000), c2236t⟩
theorem c2236tll_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tll.values = true := by
  decide +kernel
theorem c2236tlr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tlr.values = true := by
  decide +kernel
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3101620180) c2236tll c2236tlr (by decide +kernel) c2236tll_closed c2236tlr_closed
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719329553101) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 17356957557
noncomputable def c2237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03833fdccff400f1000c330303c3f0c0fd
noncomputable def c2237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff03ffc33f30cf3b33ce300cf33f3
noncomputable def c2237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2237tl c2237tr
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2237t⟩
theorem c2237tl_closed : every (GhostNGram.checkLocal c2237M c2237S 2) c2237tl.values = true := by
  decide +kernel
theorem c2237tr_closed : every (GhostNGram.checkLocal c2237M c2237S 2) c2237tr.values = true := by
  decide +kernel
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 2) c2237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2237tl c2237tr (by decide +kernel) c2237tl_closed c2237tr_closed
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 4556957577
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380fdc3f400ef3f00f100c0c3033f30f1
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcfccff3033f033cf38fce00cc3f3
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 16076957577
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7cfc00c0c3033f00f1
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffcfccff303ff0330f3b3ce3f383f3
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 17356957577
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcff303fc3f3cf38fcec0cf3f3
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 21196957577
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f40ffd0fff000f103fc43ff03c3f033f0000c3303003fc033fc
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff300cc33f30cf380fce0ff380ff3
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 781813277
noncomputable def c2242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c2242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1fc30c310c3330c3c30f31
noncomputable def c2242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2242tll c2242tlr
noncomputable def c2242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b002f0083023337ccd3c340cdc334002
noncomputable def c2242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cf333303bc0e030b0c2f308f0e
noncomputable def c2242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2242trl c2242trr
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2242t⟩
theorem c2242tll_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tll.values = true := by
  decide +kernel
theorem c2242tlr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tlr.values = true := by
  decide +kernel
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2242tll c2242tlr (by decide +kernel) c2242tll_closed c2242tlr_closed
theorem c2242trl_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242trl.values = true := by
  decide +kernel
theorem c2242trr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242trr.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2242trl c2242trr (by decide +kernel) c2242trl_closed c2242trr_closed
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 781821277
noncomputable def c2243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c3cc0330ccc0c3000c3030f0c3f30
noncomputable def c2243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c400dc3c7f3103c4cf1ccc7c310cc7031fc3003130c4f31
noncomputable def c2243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2243tll c2243tlr
noncomputable def c2243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc020008ccdf3370020334f0dfc3430d3037c0dcc370cd
noncomputable def c2243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf0f3fc3bc0e3c3b033f30b0c2330bf02cc08f020308c0e
noncomputable def c2243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2243trl c2243trr
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2243t⟩
theorem c2243tll_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tll.values = true := by
  decide +kernel
theorem c2243tlr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tlr.values = true := by
  decide +kernel
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2243tll c2243tlr (by decide +kernel) c2243tll_closed c2243tlr_closed
theorem c2243trl_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trl.values = true := by
  decide +kernel
theorem c2243trr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243trr.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2243trl c2243trr (by decide +kernel) c2243trl_closed c2243trr_closed
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 781829277
noncomputable def c2244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c3c3000cc030c0cf0c0f3000c303030c3f30
noncomputable def c2244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd3334c0d3c340cdc3c4cf130c4f3103c7cf1
noncomputable def c2244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2244tll c2244tlr
noncomputable def c2244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec03bf02c30bcc20c0b302000b002f008f02
noncomputable def c2244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0330ccf3333c3bf0ef03830ecc38033
noncomputable def c2244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2244trl c2244trr
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2244t⟩
theorem c2244tll_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tll.values = true := by
  decide +kernel
theorem c2244tlr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tlr.values = true := by
  decide +kernel
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2244tll c2244tlr (by decide +kernel) c2244tll_closed c2244tlr_closed
theorem c2244trl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244trl.values = true := by
  decide +kernel
theorem c2244trr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244trr.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2244trl c2244trr (by decide +kernel) c2244trl_closed c2244trr_closed
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 781837277
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x334c0cd0c3c4f0f1fc3c7300ccc0c73030000c030300c03000f1
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff33300ccc3333ccccff00e300cc300e30008f0023c03bc033
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 781813337
noncomputable def c2246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c2246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fc30c313cc730c3033c0c0c30f0c
noncomputable def c2246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c2246tll c2246tlr
noncomputable def c2246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c334ccdf334f0d33c7cf130340cd
noncomputable def c2246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033ccccf0ef308c0ef03bf0e
noncomputable def c2246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2246trl c2246trr
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2246t⟩
theorem c2246tll_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tll.values = true := by
  decide +kernel
theorem c2246tlr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tlr.values = true := by
  decide +kernel
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c2246tll c2246tlr (by decide +kernel) c2246tll_closed c2246tlr_closed
theorem c2246trl_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trl.values = true := by
  decide +kernel
theorem c2246trr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246trr.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2246trl c2246trr (by decide +kernel) c2246trl_closed c2246trr_closed
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 781821337
noncomputable def c2247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cf03030ccc3000cc030c3000c3030f0c0c0c
noncomputable def c2247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7f3103c70f10cc7331c0c4c31f0c4f31
noncomputable def c2247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2247tll c2247tlr
noncomputable def c2247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c0203370cd333730d3c37c0dc034c0d0c37f0d
noncomputable def c2247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf0efc3b033f308c0e3c0bf02330bc0e
noncomputable def c2247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2247trl c2247trr
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2247t⟩
theorem c2247tll_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tll.values = true := by
  decide +kernel
theorem c2247tlr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tlr.values = true := by
  decide +kernel
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2247tll c2247tlr (by decide +kernel) c2247tll_closed c2247tlr_closed
theorem c2247trl_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247trl.values = true := by
  decide +kernel
theorem c2247trr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247trr.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2247trl c2247trr (by decide +kernel) c2247trl_closed c2247trr_closed
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 781829337
noncomputable def c2248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf0c000c00c303030c300c
noncomputable def c2248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0d03370cd33c7cf13cc40f1c3c4c0d
noncomputable def c2248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2248tll c2248tlr
noncomputable def c2248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03800ec038c0e3c0bf02f008302cc0bcc2
noncomputable def c2248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33303cc033cc38f0efc3b033
noncomputable def c2248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2248trl c2248trr
noncomputable def c2248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2248tl c2248tr
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2248t⟩
theorem c2248tll_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tll.values = true := by
  decide +kernel
theorem c2248tlr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tlr.values = true := by
  decide +kernel
theorem c2248tl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2248tll c2248tlr (by decide +kernel) c2248tll_closed c2248tlr_closed
theorem c2248trl_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248trl.values = true := by
  decide +kernel
theorem c2248trr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248trr.values = true := by
  decide +kernel
theorem c2248tr_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2248trl c2248trr (by decide +kernel) c2248trl_closed c2248trr_closed
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2248tl c2248tr (by decide +kernel) c2248tl_closed c2248tr_closed
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 781813357
noncomputable def c2249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c2249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4c31f0c4f31fc300310c3330c3c33031
noncomputable def c2249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2249tll c2249tlr
noncomputable def c2249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30080cdc334ccd3037c0df3c400dc034f0d
noncomputable def c2249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cf333303bc0e3c0bf02f308f0e
noncomputable def c2249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2249trl c2249trr
noncomputable def c2249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2249tl c2249tr
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2249t⟩
theorem c2249tll_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tll.values = true := by
  decide +kernel
theorem c2249tlr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tlr.values = true := by
  decide +kernel
theorem c2249tl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2249tll c2249tlr (by decide +kernel) c2249tll_closed c2249tlr_closed
theorem c2249trl_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249trl.values = true := by
  decide +kernel
theorem c2249trr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249trr.values = true := by
  decide +kernel
theorem c2249tr_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2249trl c2249trr (by decide +kernel) c2249trl_closed c2249trr_closed
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2249tl c2249tr (by decide +kernel) c2249tl_closed c2249tr_closed
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 781829357
noncomputable def c2250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc7031f030f0cfc3000cc030c3000c3030f0c0c0c
noncomputable def c2250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c340cdc034c0df034cf1f3c40f1f0c4f31c3c400d
noncomputable def c2250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2250tll c2250tlr
noncomputable def c2250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30800ecc08f02fc08c02f0080023337ccdc008302
noncomputable def c2250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0cc333ccccf0efc3830e303bc0ecc38033
noncomputable def c2250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2250trl c2250trr
noncomputable def c2250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2250tl c2250tr
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2250t⟩
theorem c2250tll_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tll.values = true := by
  decide +kernel
theorem c2250tlr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tlr.values = true := by
  decide +kernel
theorem c2250tl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2250tll c2250tlr (by decide +kernel) c2250tll_closed c2250tlr_closed
theorem c2250trl_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250trl.values = true := by
  decide +kernel
theorem c2250trr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250trr.values = true := by
  decide +kernel
theorem c2250tr_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2250trl c2250trr (by decide +kernel) c2250trl_closed c2250trr_closed
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2250tl c2250tr (by decide +kernel) c2250tl_closed c2250tr_closed
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 781901357
noncomputable def c2251tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c73031000c0300ccc03000f1
noncomputable def c2251tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cff00e300cc300e300f7c03d3c008f00e
noncomputable def c2251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c2251tl c2251tr
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c2251t⟩
theorem c2251tl_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tl.values = true := by
  decide +kernel
theorem c2251tr_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251tr.values = true := by
  decide +kernel
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 2) c2251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c2251tl c2251tr (by decide +kernel) c2251tl_closed c2251tr_closed
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 781909357
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x10638a04aa480002810000000ca04000318e28100010631c500004e0c71400000000600aa480067140000c631c500003a70714
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000483000b06318e8002ce0c63a000ae9c18e800299d382a0154033a6954928000302000a0001438002b18c63a
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81846913) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x33a6e9c00674e0c8318c6300030000), (unpackWindows 4 3 5 0x15455240028000), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 2) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81846913) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 781765377
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cc00ec038c0e03c70f100c0c0c30c7c02
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 4621765397
noncomputable def c2254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c400f10c3c730f10c033300c000c0c030f00c33031
noncomputable def c2254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003fc0330003cc00f3c03bf00ec0008f0020c038c033
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c2254t⟩
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  decide +kernel
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 9741765397
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f300cc000f0c03830023c0080033cc0c400310c0c4300c000c0000ccc03000f1
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 11021765397
noncomputable def c2256tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaae24e86c2a920000a04aaa99ce86c2aaae73a1b0aaac9ce86c00010c5a050004c3128340000000060000043061802a92001a050aaa80ce86c
noncomputable def c2256tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001438aaae250de1524a0000c080004a183022aaa6743784aaab9d0de10001830ca04004c3166c12aaa0343784aaac9d0de1
noncomputable def c2256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2256tll c2256tlr
noncomputable def c2256trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x969a1895a025ae86256955dc9ce74255778939d0955dc31274255760339d0955d99ce742000a6862ca8002ba18b2a55760019d0955db9ce742
noncomputable def c2256trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155274315c0006250c270154674315c05539d0c570154e862a6c0554a18a9b0154000120c00062d048301546862a6c05500d0c27
noncomputable def c2256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40477231450) c2256trl c2256trr
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741369102) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x250c3a1834310c5a189625093a0e740ce800d0c49d2739ce719ce019d0c180030000), (unpackWindows 6 3 5 0xaaa80aa2a9200240028000), c2256t⟩
theorem c2256tll_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256tll.values = true := by
  decide +kernel
theorem c2256tlr_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256tlr.values = true := by
  decide +kernel
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2256tll c2256tlr (by decide +kernel) c2256tll_closed c2256tlr_closed
theorem c2256trl_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256trl.values = true := by
  decide +kernel
theorem c2256trr_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256trr.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40477231450) c2256trl c2256trr (by decide +kernel) c2256trl_closed c2256trr_closed
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 2) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741369102) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 22541765397
noncomputable def c2257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c73031000c0300ccc03000f1
noncomputable def c2257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc003f300fcc0330c038f00efc03bc033
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c2257t⟩
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tl.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257tr.values = true := by
  decide +kernel
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 2) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 781813437
noncomputable def c2258tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00f300fcc33f3000cc03330000c330303c0c33330
noncomputable def c2258tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33031330f0033c30cf0303c0f3c33cf0300f3303c
noncomputable def c2258tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c2258tll c2258tlr
noncomputable def c2258trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33730cd03334cccdcfc34c0cd033c7300dccc3430cd
noncomputable def c2258trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3300ccc0f3333cc330e30f34f0020c0383f0e
noncomputable def c2258tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2258trl c2258trr
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2258t⟩
theorem c2258tll_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tll.values = true := by
  decide +kernel
theorem c2258tlr_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tlr.values = true := by
  decide +kernel
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c2258tll c2258tlr (by decide +kernel) c2258tll_closed c2258tlr_closed
theorem c2258trl_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258trl.values = true := by
  decide +kernel
theorem c2258trr_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258trr.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2258trl c2258trr (by decide +kernel) c2258trl_closed c2258trr_closed
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 781829437
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f13034c3100c3c3030f00f1
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc033c0cc30e003b00e303b30e
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 781893437
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf3f03fccff3c3c00c3c3030f0cfc
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc023038cfd30c40f1c3c7cfd
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 781813537
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca040562aeabcc0158fbaaf30ac480002810158033ee90002dd57ab0000000006000005eb01802b120019e5000299f7ab0
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158fbd670c002deb060e0158000120c0562af59c32b2667dd55589280003020000abd60540003ef58152b27755d554002800060e
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90190465) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xcfbdd577deaabd6f5800cf7dd4aba80030000), (unpackWindows 4 3 5 0x15856240028000), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90190465) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 781813557
noncomputable def c2262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f003cc0f0f3000c0330ccc3f30
noncomputable def c2262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4f3103c7f3c0cf333c3cf0c31
noncomputable def c2262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2262tll c2262tlr
noncomputable def c2262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008ccdf3340cdf3c4c0d3c370cd
noncomputable def c2262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033ccccf0ef308c0ef03bf0e
noncomputable def c2262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2262trl c2262trr
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2262t⟩
theorem c2262tll_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tll.values = true := by
  decide +kernel
theorem c2262tlr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tlr.values = true := by
  decide +kernel
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2262tll c2262tlr (by decide +kernel) c2262tll_closed c2262tlr_closed
theorem c2262trl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262trl.values = true := by
  decide +kernel
theorem c2262trr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262trr.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2262trl c2262trr (by decide +kernel) c2262trl_closed c2262trr_closed
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 781821557
noncomputable def c2263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c733c3cf3f3c30f3c3c00c003cc0f033c
noncomputable def c2263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0370f133c7cf13cc7f31f0c4331ccc40f1
noncomputable def c2263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2263tll c2263tlr
noncomputable def c2263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b0cd3337ccd3c37f0df03430dcc340cd
noncomputable def c2263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cf333303bc0efc08cc2f308f0e
noncomputable def c2263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2263trl c2263trr
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2263t⟩
theorem c2263tll_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tll.values = true := by
  decide +kernel
theorem c2263tlr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tlr.values = true := by
  decide +kernel
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2263tll c2263tlr (by decide +kernel) c2263tll_closed c2263tlr_closed
theorem c2263trl_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263trl.values = true := by
  decide +kernel
theorem c2263trr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263trr.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2263trl c2263trr (by decide +kernel) c2263trl_closed c2263trr_closed
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 781829557
noncomputable def c2264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf0c003c00c303030c303c
noncomputable def c2264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0d03370cd33c7cf13cc40f1c3c4c0d
noncomputable def c2264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2264tll c2264tlr
noncomputable def c2264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03800ec038c0e3c0bf02f008302cc0bcc2
noncomputable def c2264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30ccf33303cc033cc38f0efc3b033
noncomputable def c2264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2264trl c2264trr
noncomputable def c2264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2264tl c2264tr
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2264t⟩
theorem c2264tll_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tll.values = true := by
  decide +kernel
theorem c2264tlr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tlr.values = true := by
  decide +kernel
theorem c2264tl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2264tll c2264tlr (by decide +kernel) c2264tll_closed c2264tlr_closed
theorem c2264trl_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264trl.values = true := by
  decide +kernel
theorem c2264trr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264trr.values = true := by
  decide +kernel
theorem c2264tr_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2264trl c2264trr (by decide +kernel) c2264trl_closed c2264trr_closed
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2264tl c2264tr (by decide +kernel) c2264tl_closed c2264tr_closed
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 781837557
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cdf0334f0f1fc3c400cdcc0c400f1000c0303ccc0f030f1
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccc3333cccccf333300cfc0330c038f00efc0380333
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 2061765577
noncomputable def c2266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033003cc0e033b0ce03c70f100c0c3c30c7c02
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2266t⟩
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  decide +kernel
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 4621765577
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb0f133c7cf1f0f0c3100c303030f00f1
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b033003f0ce303bc0e0338cce
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 5901765577
noncomputable def c2268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc00f033b0ce00cf0f1f008c3100c0c3c03c4c0e
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2268t⟩
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  decide +kernel
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 8461765577
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c400f10c3c730f10c0f3303c000c0c030f00c33031
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003cc033f00cc000f00338c0ce0c038f00efc03bc0ce
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 2) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 12301765577
noncomputable def c2270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc00f033b0ce00cf0f1f008c3100c0c3c03c4c0e
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2270t⟩
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  decide +kernel
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 16141765577
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303300fcc0e033b0ce03c70f100c0c3c30c7c02
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 18701765577
noncomputable def c2272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f1c3c4c3100c0c3cf0f3c31
noncomputable def c2272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300ffcce033b0ce333b033
noncomputable def c2272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2272tl c2272tr
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2272t⟩
theorem c2272tl_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tl.values = true := by
  decide +kernel
theorem c2272tr_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272tr.values = true := by
  decide +kernel
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2272tl c2272tr (by decide +kernel) c2272tl_closed c2272tr_closed
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 22541765577
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303300fcc0e033b0ce03c70f100c0c3c30c7c02
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 4621765597
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3038033c0cf0f1f008c3100c0c3c03c400e
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 5901765597
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf00cf033003f0f1f008c3100c0c3c03c4c0e
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 12301765597
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e3c038f0f1fc3c4f002cc0c400f1000c0303ccc0f030f1
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033ff3330033cc0cf0cccf3333300cfc03300cccf333
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 2) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 14861765597
noncomputable def c2277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ec0cc0ff03c70f100c0c3c30c7c02
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2277t⟩
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  decide +kernel
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 17421765597
noncomputable def c2278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ec0cc0ff03c70f100c0c3c30c7c02
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2278t⟩
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  decide +kernel
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 18701765597
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f1c3c4c3100c0c3cf0f3c31
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffc3fc0cfc3330fc0ff
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 22541765597
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc7f3f10cfc7f0f100fc733f1cc3c400f10c3c7303c000c0303ccc0c4f0f1
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03ffc03ff00ccc03f003fcf0cefc33bf00e0c038f00e0c338c033
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 781973237
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0df008c0e30c40f100c000cc0330f1
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 781973257
noncomputable def c2282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfcc000cc030330ccc0c3000c3030f0c0f30
noncomputable def c2282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf1ccc4f3103c703130c7f0ccc30f0c00c4331
noncomputable def c2282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2282tll c2282tlr
noncomputable def c2282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdfc340cdc33430dcc34c0d003700df034f0d
noncomputable def c2282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f33c3bf0ec0cfcc2303bf02f008f02330bc0e
noncomputable def c2282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2282trl c2282trr
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2282t⟩
theorem c2282tll_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tll.values = true := by
  decide +kernel
theorem c2282tlr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tlr.values = true := by
  decide +kernel
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2282tll c2282tlr (by decide +kernel) c2282tll_closed c2282tlr_closed
theorem c2282trl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282trl.values = true := by
  decide +kernel
theorem c2282trr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282trr.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2282trl c2282trr (by decide +kernel) c2282trl_closed c2282trr_closed
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 781973277
noncomputable def c2283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c3cc0330ccc0c3000c3030f0c3f30
noncomputable def c2283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c400dc3c7f3103c4cf1ccc7c310cc7031fc3003130c4f31
noncomputable def c2283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2283tll c2283tlr
noncomputable def c2283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc020008ccdf3370020334f0dfc3430d3037c0dcc370cd
noncomputable def c2283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcccf0f3fc3bc0e3c3b033f30b0c2330bf02cc08f020308c0e
noncomputable def c2283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2283trl c2283trr
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2283t⟩
theorem c2283tll_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tll.values = true := by
  decide +kernel
theorem c2283tlr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tlr.values = true := by
  decide +kernel
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2283tll c2283tlr (by decide +kernel) c2283tll_closed c2283tlr_closed
theorem c2283trl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283trl.values = true := by
  decide +kernel
theorem c2283trr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283trr.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2283trl c2283trr (by decide +kernel) c2283trl_closed c2283trr_closed
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 781973297
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccc0df008c0e30c40f100c000cc0330f1
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 781973337
noncomputable def c2285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc030f30fcc000cf0c033000c303030c3330
noncomputable def c2285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c4f3103c4f0cf03030ccc33f0c
noncomputable def c2285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2285tll c2285tlr
noncomputable def c2285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd3334f0df3c4c0df037f0d
noncomputable def c2285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc3b033cccfc0efc0bcc23038f0e
noncomputable def c2285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2285trl c2285trr
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2285t⟩
theorem c2285tll_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tll.values = true := by
  decide +kernel
theorem c2285tlr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tlr.values = true := by
  decide +kernel
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2285tll c2285tlr (by decide +kernel) c2285tll_closed c2285tlr_closed
theorem c2285trl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285trl.values = true := by
  decide +kernel
theorem c2285trr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285trr.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2285trl c2285trr (by decide +kernel) c2285trl_closed c2285trr_closed
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 781973357
noncomputable def c2286tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c2286tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4c31f0c4f31fc300310c3330c3c33031
noncomputable def c2286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c2286tll c2286tlr
noncomputable def c2286trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337f0d03370cd3037c0df3c400dc034f0d
noncomputable def c2286trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf0efc3b033f308c0ef008f02fc0bc0e
noncomputable def c2286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2286trl c2286trr
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2286t⟩
theorem c2286tll_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tll.values = true := by
  decide +kernel
theorem c2286tlr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tlr.values = true := by
  decide +kernel
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c2286tll c2286tlr (by decide +kernel) c2286tll_closed c2286tlr_closed
theorem c2286trl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286trl.values = true := by
  decide +kernel
theorem c2286trr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286trr.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2286trl c2286trr (by decide +kernel) c2286trl_closed c2286trr_closed
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 781973377
noncomputable def c2287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0c0c3300cfcc000c3030330ccc0c3000c3030f0c0f30
noncomputable def c2287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c400d03c70f133c4c31f0c40313c33f0cc0c4f31
noncomputable def c2287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2287tll c2287tlr
noncomputable def c2287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c023c0b002f33400230080cdc334f0d3037c0dfc34ccd
noncomputable def c2287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f300cf0330ccfc0e3c3b00ef30800e303bf0e
noncomputable def c2287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2287trl c2287trr
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2287t⟩
theorem c2287tll_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tll.values = true := by
  decide +kernel
theorem c2287tlr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tlr.values = true := by
  decide +kernel
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2287tll c2287tlr (by decide +kernel) c2287tll_closed c2287tlr_closed
theorem c2287trl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287trl.values = true := by
  decide +kernel
theorem c2287trr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287trr.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2287trl c2287trr (by decide +kernel) c2287trl_closed c2287trr_closed
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 781973437
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40cf1300f0cc3ccc0c43330cccc33030000c0303000cc0003c
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ccccf30c038330e300cc0ccd3333400cdcc037330d30334f002
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 781973457
noncomputable def c2289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc0df008c0e30c40f100c003cc0f30f1
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2289t⟩
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  decide +kernel
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 781973477
noncomputable def c2290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f0f30fcc003cf0c033000c303030c3330
noncomputable def c2290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf100340f1c3c4cf1fcf0c310cf333c3cf0f31
noncomputable def c2290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2290tll c2290tlr
noncomputable def c2290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30080cdc334ccdcc34f0d3037c0d0c37f0d
noncomputable def c2290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccf0efc3b033f308c0e3c0bf02330bc0e
noncomputable def c2290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2290trl c2290trr
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2290t⟩
theorem c2290tll_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tll.values = true := by
  decide +kernel
theorem c2290tlr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tlr.values = true := by
  decide +kernel
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2290tll c2290tlr (by decide +kernel) c2290tll_closed c2290tlr_closed
theorem c2290trl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trl.values = true := by
  decide +kernel
theorem c2290trr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290trr.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2290trl c2290trr (by decide +kernel) c2290trl_closed c2290trr_closed
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 781973497
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cfc023037c0d30380f130c7c3130f003000f303cf0f30f1
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 781973537
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1370ca040563aaaac42b120000a040000003281000b55566c000299d59b000000000600000566e1800158033aa900562aaaac4
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158eace2ec002d66e60e0158000120c0562ab38bb2b22675553589280003020000aacdc540003ab37152b235555534002800060e
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739942360853) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xcead5557566aaceb3700ce7554aaa80030000), (unpackWindows 4 3 5 0x15856240028000), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 2) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739942360853) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 781973557
noncomputable def c2293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00f303c30f0f3000c0330ccc3f30
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4c31ccf0f3cfcf0f31
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2293tll c2293tlr
noncomputable def c2293trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02c334ccdf337f0d3037c0d3c340cd
noncomputable def c2293trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf033ccccf0ef308c0ef03bf0e
noncomputable def c2293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2293trl c2293trr
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2293t⟩
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tll.values = true := by
  decide +kernel
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tlr.values = true := by
  decide +kernel
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293trl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293trl.values = true := by
  decide +kernel
theorem c2293trr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293trr.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2293trl c2293trr (by decide +kernel) c2293trl_closed c2293trr_closed
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 781973577
noncomputable def c2294tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33000cc03330cccc33c30000c00c300f0c0fc30
noncomputable def c2294tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf0033c30cf0cc3c300f3c03c030f3cc3c
noncomputable def c2294tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c2294tlll c2294tllr
noncomputable def c2294tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0340cf1cf3c400f1cf0c40331cccc730f1
noncomputable def c2294tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x334330dccc34c30d0f0373c0d00c37c30d
noncomputable def c2294tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c2294tlrl c2294tlrr
noncomputable def c2294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c2294tll c2294tlr
noncomputable def c2294trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf337cccd0f3340ccdf033430cdcc334cccd
noncomputable def c2294trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf308f0c20330830c23f008f3020030b30c2
noncomputable def c2294trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2294trll c2294trlr
noncomputable def c2294trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc330e3cc383c0e3f308300e3c038fc0e
noncomputable def c2294trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cfc0f3333cfc333330cfcc3330cccc0f3
noncomputable def c2294trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c2294trrl c2294trrr
noncomputable def c2294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c2294trl c2294trr
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 6 3 2 0x3f30fc300), c2294t⟩
theorem c2294tlll_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tlll.values = true := by
  decide +kernel
theorem c2294tllr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tllr.values = true := by
  decide +kernel
theorem c2294tll_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c2294tlll c2294tllr (by decide +kernel) c2294tlll_closed c2294tllr_closed
theorem c2294tlrl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tlrl.values = true := by
  decide +kernel
theorem c2294tlrr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tlrr.values = true := by
  decide +kernel
theorem c2294tlr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c2294tlrl c2294tlrr (by decide +kernel) c2294tlrl_closed c2294tlrr_closed
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c2294tll c2294tlr (by decide +kernel) c2294tll_closed c2294tlr_closed
theorem c2294trll_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294trll.values = true := by
  decide +kernel
theorem c2294trlr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294trlr.values = true := by
  decide +kernel
theorem c2294trl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2294trll c2294trlr (by decide +kernel) c2294trll_closed c2294trlr_closed
theorem c2294trrl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294trrl.values = true := by
  decide +kernel
theorem c2294trrr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294trrr.values = true := by
  decide +kernel
theorem c2294trr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c2294trrl c2294trrr (by decide +kernel) c2294trrl_closed c2294trrr_closed
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c2294trl c2294trr (by decide +kernel) c2294trl_closed c2294trr_closed
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 8461997217
noncomputable def c2295tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a92001985400032936150000000ca05577cd949a82a920000a040003283281000b36526a0097c1949a855df06526a000299949a8000000006000004d94180000b06526a0097cd949a8
noncomputable def c2295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001438002999450e7aaeca4d8f4004b29363d2aaeca4d8f549280003022aae00418f4aabb2937b17aaeca4dec5eab80107b17aae0019ec4aab80107b10012ca4dec5eab801063d
noncomputable def c2295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733231474609) c2295tll c2295tlr
noncomputable def c2295trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x149b289c05500ccbd3000149b120d577cd9454e0154000120c05500cca2755df0651539577999454e025f06515395778000842000b3651439577800081a025e6651538097cd9454e
noncomputable def c2295trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f5526ca5fbbd549b297eef5020ca5f0154083297d2f5020ca5f015549b297c055526cbd34bd549b2f4d2f5020cbd3bbd40332f4c055020cbd3bbd40832f4eef5526cbd3
noncomputable def c2295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302718106579) c2295trl c2295trr
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739853582) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26ca41943328ca4c008526c041803300030000), (unpackWindows 11 3 5 0xf55caabaaef025f77a92f500aa2a9200240028000), c2295t⟩
theorem c2295tll_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tll.values = true := by
  decide +kernel
theorem c2295tlr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tlr.values = true := by
  decide +kernel
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733231474609) c2295tll c2295tlr (by decide +kernel) c2295tll_closed c2295tlr_closed
theorem c2295trl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295trl.values = true := by
  decide +kernel
theorem c2295trr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295trr.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302718106579) c2295trl c2295trr (by decide +kernel) c2295trl_closed c2295trr_closed
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739853582) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 14861997217
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cdf0337300dfc3c4300d0033400f10c3c73030000c03030cc0c4f0f1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00fff333cccccf333000ffc03300ccff00e0c038f00e300cc3333
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 2) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 21261997217
noncomputable def c2297tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a920000a04002c5958a8025f16562a000299958a8000000006000004593180000a664e2a009799958a8
noncomputable def c2297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x524a0000c08004b2b17b10012cac58f400032b16150000c98ca04aa480066150000c9c5854004b2717b1
noncomputable def c2297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2297tll c2297tlr
noncomputable def c2297trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x138b120c097c5955460154000120c097c593546000a664d438002c59350e025e664d5180979995546
noncomputable def c2297trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bd558b2b5d2f5562cacf4bd40332b5d2f500ccacf0154033269c000562c9a701540332b3c055562cacf
noncomputable def c2297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90358915) c2297trl c2297trr
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22ca99958b26664d958b271ac5803300030000), (unpackWindows 6 3 5 0x9780aa2a9200240028000), c2297t⟩
theorem c2297tll_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tll.values = true := by
  decide +kernel
theorem c2297tlr_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tlr.values = true := by
  decide +kernel
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2297tll c2297tlr (by decide +kernel) c2297tll_closed c2297tlr_closed
theorem c2297trl_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297trl.values = true := by
  decide +kernel
theorem c2297trr_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297trr.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90358915) c2297trl c2297trr (by decide +kernel) c2297trl_closed c2297trr_closed
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 782053237
noncomputable def c2298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cf0f130f7c02c330c3100c000c03300f1
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2298t⟩
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  decide +kernel
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 782053277
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033f00800e30380f1c3c70cc00c00cc30c4c3d
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 782053397
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303dcc0f430f13c3c7f0f1f03333031000c000cc3033000f1
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccc3333cccccf333300cfc0330c038f00efc0380333
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 782053437
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fc3ff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcfdf008c0e30f7c3d30c40f1c3c4cfd
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 782053457
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc3df008c0e30c40f100c00fcc3f30f1
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 782053477
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc3df008c0e30c40f100c00fcc3f30f1
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 2062061217
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc4303d0cfc733f13cfc4c0f1f03c73031000c30030003c403f1
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00f3c33bf0ce300cc300ecc03bc0fd003f4c0fd3c00830ce
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 14862061217
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303dcc0f733f13cfc7f3f1003c403f1000c33030cc0c433f1
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fff0ce300ccc03f0c03830ce303f7c0fd3c008f0ce
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 2062069217
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033003cc0e033b0cec3c4c3d00c0c3103c7c02
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
