import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1054M : Machine 4 := unpackMachine4 21099841537
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32fff00c10f07cfc0ff00fc00c03f033f0ffc
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcffefffbc0333fbcfe30fbc3e03f83fe
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 21099841577
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc03ef00cc3f0304c3200c00fc0ff03f2
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 21099841597
noncomputable def c1056tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c130c8ffcfff00c133f3cfc00c03f003f03fc
noncomputable def c1056tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3ef3c8ff23ccbf3233cbff2
noncomputable def c1056tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1056tll c1056tlr
noncomputable def c1056trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fc0fffe000fc03f3f83fefcf80fe33f8ffe
noncomputable def c1056trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fcf3f0f0ffc330fff3f
noncomputable def c1056tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1056trl c1056trr
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1056t⟩
theorem c1056tll_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tll.values = true := by
  decide +kernel
theorem c1056tlr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tlr.values = true := by
  decide +kernel
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1056tll c1056tlr (by decide +kernel) c1056tll_closed c1056tlr_closed
theorem c1056trl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trl.values = true := by
  decide +kernel
theorem c1056trr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056trr.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1056trl c1056trr (by decide +kernel) c1056trl_closed c1056trr_closed
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 747849537
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03043c10ff00fcc3f33fcffc03f03fc0cf000c3c30f3c303c
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3f80fe33f83fe30fbc3200fbfcd0f34fcd30cbc3e
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 21227873217
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323f37fcdf3343c133343cdffc03f03fc0cf000c3c30f3c00c1
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ffffef0cc0ff0ff8cfef3fbc3e00f8c3e03f8ffe
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 747889237
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f04f0cfc300c1c3c030c00c3c3003c330c
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fef0cc03e30f80fef334c323f07fc13337c32
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 747889257
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ef0cfccdc304ccd30c8f0cfc3030c00c3c30cc300c1
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 747889337
noncomputable def c1061tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c033fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0cffc30f30cfcc303f0c3f033fc0cfc0300c0c0f030330c
noncomputable def c1061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1061tll c1061tlr
noncomputable def c1061trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c320ccc8f3cd3ff34303200304f0cdff333f3ccfff30fccd
noncomputable def c1061trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf0f33f3ccf3f33f0ccf333000f80c3e3c0ccff33
noncomputable def c1061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1061trl c1061trr
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1061t⟩
theorem c1061tll_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tll.values = true := by
  decide +kernel
theorem c1061tlr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tlr.values = true := by
  decide +kernel
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1061tll c1061tlr (by decide +kernel) c1061tll_closed c1061tlr_closed
theorem c1061trl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trl.values = true := by
  decide +kernel
theorem c1061trr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061trr.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1061trl c1061trr (by decide +kernel) c1061trl_closed c1061trr_closed
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 747889357
noncomputable def c1062tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300cfc033fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c1062tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc100037fcccfcf33ffcc0fc33ff0cff030330cfcc33f0cc
noncomputable def c1062tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c1062tll c1062tlr
noncomputable def c1062trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c320ccc8f3cd3ff3430323fc34f0cd03034fc0d3cc34fccd
noncomputable def c1062trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffccf0f33f3ccf3f33f0ccf333000f80c3e3c0ccff33
noncomputable def c1062tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1062trl c1062trr
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1062t⟩
theorem c1062tll_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tll.values = true := by
  decide +kernel
theorem c1062tlr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tlr.values = true := by
  decide +kernel
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c1062tll c1062tlr (by decide +kernel) c1062tll_closed c1062tlr_closed
theorem c1062trl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062trl.values = true := by
  decide +kernel
theorem c1062trr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062trr.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1062trl c1062trr (by decide +kernel) c1062trl_closed c1062trr_closed
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 747889377
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c833323c337f0cd0c0c8f30cfcc33f00c000c3f0300cc3000c1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff0f3ff0f8f033fc0cc0c3e0f0f8f03efccc8003efc0f8fc3e
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 747889457
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03ec0fbccdf304ccd30cb0c1fcf00c1ccf0030f0c033c3cf0cc1
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 747889497
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf300fbccd30cbc330304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 747897237
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x46807cc1d856e000e7c000000032010001cc6a046b75000050c00000000601a748000180ba94000060215b800354c
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xadd53e62106b75731a83900013e621040020f98d35234e000f895cd38003e25add4000dca6ea70f98d35
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436264418333) c1066tll c1066tlr
noncomputable def c1066trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2039f2b88002000068eba9c0001a380468000382baa039f315410a8073e5d542a01cf9754e68000382
noncomputable def c1066trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x542a01cefcd50a807cbe3042a01cefcdcd3800048300203e62baaea80f98aea234e000120c10a807cbe3
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206208277218) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162674773) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x73e007c1f3001cc0018000), (unpackWindows 13 3 5 0x42b7542a0856ea80010ba9ca734046d6ea734e469c0020000), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436264418333) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trl.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trr.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206208277218) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162674773) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 747897257
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbe543f6a4440007b5c911be5400008040000003201be54000183657c800050c95f2000d551e74800018000000000600874800018085d2000060257c8003af8
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x257cd7da949be6001fb57657c8fda94100015f6a526f9557da949cc2e000fc9657c800c829011e01fb4754438003f2523ce000fc940020fdae3d
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3479460900125) c1067tll c1067tlr
noncomputable def c1067trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbe6401fafa80090ebebea00080001e3af980000bb2caa401fafab32b8075f65ca880000e0812b8075f65caa43afb576f990ebed5d54ae01d7d940478000382
noncomputable def c1067trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x152b8075cfbccae01d73ed52b8003cfbccae000f3ec12b8075cfb23ce000120f30b8000483be643afafa80090fdabf2510e000120c12b807eceb
noncomputable def c1067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481354890218) c1067trl c1067trr
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2431380829) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x75f007e1fb401d40018000), (unpackWindows 16 3 5 0x95f3995d52b8257cc2f7ccb2a90012be60023ef9511e7510f95100020000), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3479460900125) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067trl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trl.values = true := by
  decide +kernel
theorem c1067trr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trr.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481354890218) c1067trl c1067trr (by decide +kernel) c1067trl_closed c1067trr_closed
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2431380829) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 747897277
noncomputable def c1068tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ea6807cc1d0000000c804000731a811011a01f3075d5b80039f000000000601a748000180856e000d53215b80039f0
noncomputable def c1068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaddc39f31540004f98841856f3e62106b750f98d35534e000f89615bf31a72900083e634d615bcf98839
noncomputable def c1068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 606529928741) c1068tll c1068tlr
noncomputable def c1068trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x80e7cae2ba9a0000e08002000068eadd40001a3af0a8073e5dade039f3156eea8073e5d042a01cf9740468000382
noncomputable def c1068trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbc2a01cefcc10a807cbe3042a01cefcd4d38000483addc3e62ba80080f98aea234e000120eeea807cbe3
noncomputable def c1068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987164945122) c1068trl c1068trr
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162674773) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x73e007c1f3001cc0018000), (unpackWindows 14 3 5 0x215bde15042b7756b780010addd7534046d6ea534e469c0020000), c1068t⟩
theorem c1068tll_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tll.values = true := by
  decide +kernel
theorem c1068tlr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tlr.values = true := by
  decide +kernel
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 606529928741) c1068tll c1068tlr (by decide +kernel) c1068tll_closed c1068tlr_closed
theorem c1068trl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trl.values = true := by
  decide +kernel
theorem c1068trr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trr.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987164945122) c1068trl c1068trr (by decide +kernel) c1068trl_closed c1068trr_closed
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162674773) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 747897337
noncomputable def c1069tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1069tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00cfffc0000c0c033f3f03f3c3fcf03cfc0fff0
noncomputable def c1069tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1069tlll c1069tllr
noncomputable def c1069tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c3cc33f30c0fc33fc0c030303c0c3f030330c
noncomputable def c1069tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x1fcf30ffccfff33fccc3c333f0cc3f330f3cc
noncomputable def c1069tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c1069tlrl c1069tlrr
noncomputable def c1069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c1069tll c1069tlr
noncomputable def c1069trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f33430cd3c3343ccd0cc340f0d003040c0d00c343f0d
noncomputable def c1069trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332030c83c3200cc800323cf343fcd3ff343032
noncomputable def c1069trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1069trll c1069trlr
noncomputable def c1069trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3330f0ccfc330cccc30330fcc8003e030f8f033
noncomputable def c1069trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff30cfccf3f30ffcc3cf33fccc30f33c3ccfcf3
noncomputable def c1069trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1069trrl c1069trrr
noncomputable def c1069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1069trl c1069trr
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1069t⟩
theorem c1069tlll_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tlll.values = true := by
  decide +kernel
theorem c1069tllr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tllr.values = true := by
  decide +kernel
theorem c1069tll_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1069tlll c1069tllr (by decide +kernel) c1069tlll_closed c1069tllr_closed
theorem c1069tlrl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tlrl.values = true := by
  decide +kernel
theorem c1069tlrr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tlrr.values = true := by
  decide +kernel
theorem c1069tlr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c1069tlrl c1069tlrr (by decide +kernel) c1069tlrl_closed c1069tlrr_closed
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c1069tll c1069tlr (by decide +kernel) c1069tll_closed c1069tlr_closed
theorem c1069trll_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trll.values = true := by
  decide +kernel
theorem c1069trlr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trlr.values = true := by
  decide +kernel
theorem c1069trl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1069trll c1069trlr (by decide +kernel) c1069trll_closed c1069trlr_closed
theorem c1069trrl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trrl.values = true := by
  decide +kernel
theorem c1069trrr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trrr.values = true := by
  decide +kernel
theorem c1069trr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1069trrl c1069trrr (by decide +kernel) c1069trrl_closed c1069trrr_closed
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1069trl c1069trr (by decide +kernel) c1069trl_closed c1069trr_closed
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 747897357
noncomputable def c1070tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1070tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0cfffc0f00cfc033f3f03f3c3fcf03cfc0fff0
noncomputable def c1070tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1070tlll c1070tllr
noncomputable def c1070tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf30fcccff330f3ccffc30f0cc3cc33f30c3fc33f0cc
noncomputable def c1070tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0d0c034f00d0303400c1fff30000103004000d
noncomputable def c1070tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c1070tlrl c1070tlrr
noncomputable def c1070tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261132) c1070tll c1070tlr
noncomputable def c1070trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f33430cd3c3343ccd03c343f0d00c34330d3cc34ff0d
noncomputable def c1070trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332030c83c3200cc800323cf343fcd3ff343032
noncomputable def c1070trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1070trll c1070trlr
noncomputable def c1070trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3330f0ccfc330cccc30330fcc8003e030f8f033
noncomputable def c1070trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff30cfccf3f30ffcc3cf33fccc30f33c3ccfcf3
noncomputable def c1070trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1070trrl c1070trrr
noncomputable def c1070tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c1070trl c1070trr
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1070t⟩
theorem c1070tlll_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tlll.values = true := by
  decide +kernel
theorem c1070tllr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tllr.values = true := by
  decide +kernel
theorem c1070tll_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1070tlll c1070tllr (by decide +kernel) c1070tlll_closed c1070tllr_closed
theorem c1070tlrl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tlrl.values = true := by
  decide +kernel
theorem c1070tlrr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tlrr.values = true := by
  decide +kernel
theorem c1070tlr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c1070tlrl c1070tlrr (by decide +kernel) c1070tlrl_closed c1070tlrr_closed
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261132) c1070tll c1070tlr (by decide +kernel) c1070tll_closed c1070tlr_closed
theorem c1070trll_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070trll.values = true := by
  decide +kernel
theorem c1070trlr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070trlr.values = true := by
  decide +kernel
theorem c1070trl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1070trll c1070trlr (by decide +kernel) c1070trll_closed c1070trlr_closed
theorem c1070trrl_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070trrl.values = true := by
  decide +kernel
theorem c1070trrr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070trrr.values = true := by
  decide +kernel
theorem c1070trr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1070trrl c1070trrr (by decide +kernel) c1070trrl_closed c1070trrr_closed
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c1070trl c1070trr (by decide +kernel) c1070trl_closed c1070trr_closed
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 747897437
noncomputable def c1071tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f0fc3c3f3303fcc3ff303f0c3fc30000c0f030fc0c0f330
noncomputable def c1071tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf3f03c3f0f3fc3c3ffc3fff0ff3c0f3f0fcfc0f03c
noncomputable def c1071tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c1071tlll c1071tllr
noncomputable def c1071tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffc00004f3fcfcff0fffcfc3f0fcfc3fcf3ff3c3c3f3fcfc
noncomputable def c1071tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc343c0d3f037fc0d3c037f00d00304000d0c0340c0d
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3073) c1071tlrl c1071tlrr
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c1071tll c1071tlr
noncomputable def c1071trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccd3f33430cd3c337f0cd0fc34ff0d3cc37f30d03c37ff0d
noncomputable def c1071trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c800320c0c80c320ff34ffcd0cf34f3cdfcf37ffcd
noncomputable def c1071trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c1071trll c1071trlr
noncomputable def c1071trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccccf0330f0ccfc33000f80c3e0ccc80f320fcc83033
noncomputable def c1071trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc33f33cfcc3ff33c3cc3cf30fcccff330c3ccfcf3
noncomputable def c1071trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c1071trrl c1071trrr
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1071t⟩
theorem c1071tlll_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlll.values = true := by
  decide +kernel
theorem c1071tllr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tllr.values = true := by
  decide +kernel
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c1071tlll c1071tllr (by decide +kernel) c1071tlll_closed c1071tllr_closed
theorem c1071tlrl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlrl.values = true := by
  decide +kernel
theorem c1071tlrr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlrr.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3073) c1071tlrl c1071tlrr (by decide +kernel) c1071tlrl_closed c1071tlrr_closed
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trll_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trll.values = true := by
  decide +kernel
theorem c1071trlr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trlr.values = true := by
  decide +kernel
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c1071trll c1071trlr (by decide +kernel) c1071trll_closed c1071trlr_closed
theorem c1071trrl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trrl.values = true := by
  decide +kernel
theorem c1071trrr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trrr.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c1071trrl c1071trrr (by decide +kernel) c1071trrl_closed c1071trrr_closed
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 747897457
noncomputable def c1072tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1b2c400381c1d65b2c381c4844000081c792110000000031005265b0000d58065b2c0000100596cb00000c0d4996c00032d51265b00000b0c4996c000c5500f1c9000003000000000000c0041c9000003005872400000c01265b00030b54
noncomputable def c1072tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x120d581c6500048c4207195b2d231081c6565b2d581c492596cb4207124900001581c492596cb0e07125900010381c78f5265b0003102d65b2c000058c443c70000e0256cb5800e07074b1070000e0252d61c00038094000042071249
noncomputable def c1072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1163939814429) c1072tll c1072tlr
noncomputable def c1072trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1b2d2310819726cb4800e065c80012310819726cb5800001c09b2c4000007020043c00001c08000400000f0e01264031581b404990035606d2d26400d581b4049900c4206d00048c5607195b2d231581c652d264031081b4b49900c5606d
noncomputable def c1072trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xb49900c55b832d26400d56e0c049900c55b832d26403106e0cb4990000db830126403106e0c049900355b832d61c0000240cb1070000090310f1c0000240db2d2315819726cb48356065c800123158197200048381c65e8049900381b73
noncomputable def c1072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77533288818) c1072trl c1072trr
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 478090213465189) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xc5600d580c42000380381c00c5400d500c40000c0000c0000), (unpackWindows 14 3 6 0x4996cb49901265b2d66cb4800120043d96cb2d61c43c72c41db2c4000100000), c1072t⟩
theorem c1072tll_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tll.values = true := by
  decide +kernel
theorem c1072tlr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tlr.values = true := by
  decide +kernel
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1163939814429) c1072tll c1072tlr (by decide +kernel) c1072tll_closed c1072tlr_closed
theorem c1072trl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trl.values = true := by
  decide +kernel
theorem c1072trr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trr.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77533288818) c1072trl c1072trr (by decide +kernel) c1072trl_closed c1072trr_closed
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 478090213465189) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 747897477
noncomputable def c1073tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x42b71f31a9b8042b7d4f989b8baeb71f31a9b8042b7c4f989b8042b71cf989b8baeb7c4f989b8baeb7d4f989b8042b7d3b989b8042b7c3b989b8baeb7d3b989b85b4e9000001800000000000180234e900000180baeb7c3b989b8baeb71cf989b8
noncomputable def c1073tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x42b7000039f0042b71f31a5ccbaeb7000039f0042b7d4f985cc042b7c4f985ccbaeb7d4f985ccbaeb71f31a5cc042b71cf985cc042b7d3b985ccbaeb71cf985cc042b7c3b985cc042b7000035ccbaeb7c3b985ccbaeb7d3b985ccbaeb7c4f985cc
noncomputable def c1073tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3288325746079180) c1073tlll c1073tllr
noncomputable def c1073tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x42b7d4f9872d042b7c4f9872dbaeb7d4f9872d042b71cf9872d042b7d3b9872dbaeb71cf9872dbaeb7c4f9872d042b7c3b9872dbada700003e25baeb7c3b9872dadd6d0007cc1d000001f31a8110008d0007cc1d011a700003e25baeb7d3b9872d
noncomputable def c1073tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x10c69dcc555d6ebc69dcc55856ebc69dcc55856ebe61dcc5500000d4f988415d6ebe61dcc5500010e61dcc55000001cf9884100000c3b9884100000d3b988415d6eb00f98d35042b71f31a72d0000400f98d35856eb00f98d3500000c4f98841
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3288326269413165) c1073tlrl c1073tlrr
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12801) c1073tll c1073tlr
noncomputable def c1073trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xadd7500073e5dadd75e634ee5d00215e634ee5dadd759f30ee5dadd757730ee5d002157730ee5d002159f30ee5d856ebc6a7cc5500010e627cc555d6ebc6a7cc555d6ebe627cc55856eb00e7cc550001000e7cc55856ebe627cc5500010c6a7cc55
noncomputable def c1073trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x5d6ebc69dcae2856ebe61dcae200010e61dcae2856eb0000068e000040000068e5d6eb0000068e5d6ebe61dcae20008d00000382add75e6353e5d00215e6353e5dadd759f313e5dadd7577313e5d0021577313e5d002159f313e5dadd6d00000382
noncomputable def c1073trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2289218043485) c1073trll c1073trlr
noncomputable def c1073trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xbada7000004830001000f98aea011a7000004835d6eb00f98aea856ebc6a7cae200010c6a7cae2856eb00f98aea00010e627cae25d6ebe627cae2856ebe627cae2856eb00e7cae200010c69dcae25d6eb00e7cae20001000e7cae25d6ebc6a7cae2
noncomputable def c1073trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x215e6353bf3002159f313bf3add75e6353bf30021577313bf30021500073bf3add7577313bf3add759f313bf300215e634ebf3002159f30ebf3add75e634ebf3002157730ebf3002150007cbe3add757730ebf3add759f30ebf3add7500073bf3
noncomputable def c1073trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3058244348529635) c1073trrl c1073trrr
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2347370463218402) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1643679704403029) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 4 5 0xc6a7ce627c00e7cc69dce61dc0007c1f31ad4f98c4f981cf98d3b98c3b9800f98e63539f3137731300073e634e9f30e7730e0000300000), (unpackWindows 13 4 5 0x42b7baeb700215add7500010add6d0008d856eb5d6ebbada7011a70000400000), c1073t⟩
theorem c1073tlll_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073tlll.values = true := by
  decide +kernel
theorem c1073tllr_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073tllr.values = true := by
  decide +kernel
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3288325746079180) c1073tlll c1073tllr (by decide +kernel) c1073tlll_closed c1073tllr_closed
theorem c1073tlrl_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073tlrl.values = true := by
  decide +kernel
theorem c1073tlrr_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073tlrr.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3288326269413165) c1073tlrl c1073tlrr (by decide +kernel) c1073tlrl_closed c1073tlrr_closed
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12801) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trll_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073trll.values = true := by
  decide +kernel
theorem c1073trlr_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073trlr.values = true := by
  decide +kernel
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2289218043485) c1073trll c1073trlr (by decide +kernel) c1073trll_closed c1073trlr_closed
theorem c1073trrl_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073trrl.values = true := by
  decide +kernel
theorem c1073trrr_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073trrr.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3058244348529635) c1073trrl c1073trrr (by decide +kernel) c1073trrl_closed c1073trrr_closed
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2347370463218402) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 3) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1643679704403029) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
